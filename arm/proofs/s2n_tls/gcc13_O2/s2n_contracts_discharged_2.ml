(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contract hypotheses of committed specs discharged for concrete callees    *)
(* from the proved theorems of those callees (2): the recv contract          *)
(* s2n_extension_recv_recv_contract_gcc13_O2 (s2n_extension_recv_spec.ml)    *)
(* for two recv callbacks of ClientHello extensions whose region (wa,wl) is  *)
(* the first 4 bytes of the connection, a 32-bit word of flags with contents *)
(* cw:                                                                       *)
(*                                                                           *)
(* - s2n_client_ems_recv (extended_master_secret): for empty data d the      *)
(*   result is success and the word becomes cw with bit 12 (ems_negotiated)  *)
(*   set; otherwise the error is S2N_ERR_UNSUPPORTED_EXTENSION and the word  *)
(*   keeps its contents. Empty data (d = []) is the case of equal cursors,   *)
(*   as the length of d is the difference of the cursors.                   *)
(* - s2n_ec_point_format_recv (ec_point_formats): success for any data, and  *)
(*   the word becomes cw with bit 4 (ec_point_formats) set.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_ems_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ec_point_format_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_ems_recv"; "s2n_ec_point_format_recv";
   "S2N_ERR_UNSUPPORTED_EXTENSION"];;

let S2N_CD2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_ems_recv"; "s2n_ec_point_format_recv"];;

(* The 4 bytes of a region as its 32-bit word                               *)

let S2N_CD2_BYTES4 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,4)) s = val(read (memory :> bytes32 a) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The end of the two cases (the frame of the theorem resolved first)       *)

let S2N_CD2_EMS_CASE_TAC =
  ARM_BIGSTEP_TAC S2N_CD2_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ONCE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[S2N_CD2_BYTES4] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CD2_CLIENT_EMS_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw d.
     s2n_extension_recv_recv_contract_gcc13_O2
      (word(pc + s2n_client_ems_recv)) 256 pc tga mmf msf tlsb ea el ev
      conn cc conn 4 cw d (d = [])
      (if d = [] then val(word_or (word cw:int32) (word 4096)) else cw)
      S2N_ERR_UNSUPPORTED_EXTENSION`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `d:byte list`
    then ASSUME_TAC(CONJUNCT1(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th))
    else NO_TAC) THEN
  SUBGOAL_THEN `read (memory :> bytes32 conn) s0 = word cw:int32`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_CD2_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `word cw:int32`;
    `rc:int32`; `wc:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`]
   S2N_CLIENT_EMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `wc:int32 = rc` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `d:byte list = []` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; SUB_REFL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_CD2_EMS_CASE_TAC;
    SUBGOAL_THEN `~(d:byte list = [])` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
      UNDISCH_TAC `~(wc:int32 = rc)` THEN
      UNDISCH_TAC `val(rc:int32) <= val(wc:int32)` THEN
      REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_CD2_EMS_CASE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* s2n_ec_point_format_recv: success, with bit 4 of the word set.            *)
(* ------------------------------------------------------------------------- *)

let S2N_CD2_EC_POINT_FORMAT_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw d err.
     s2n_extension_recv_recv_contract_gcc13_O2
      (word(pc + s2n_ec_point_format_recv)) 256 pc tga mmf msf tlsb ea el ev
      conn cc conn 4 cw d T (val(word_or (word cw:int32) (word 16))) err`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read (memory :> bytes32 conn) s0 = word cw:int32`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_CD2_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `word cw:int32`; `pc:num`;
    `returnaddress:int64`]
   S2N_EC_POINT_FORMAT_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  S2N_CD2_EMS_CASE_TAC);;
