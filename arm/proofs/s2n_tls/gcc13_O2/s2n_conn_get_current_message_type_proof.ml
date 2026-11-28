(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_conn_get_current_message_type_spec.ml: the    *)
(* loads of the three fields, the choice of the table by CSEL, and the load  *)
(* of the entry, whose address the simulation computes from the sign         *)
(* extension of the message number (LDRSW) shifted by 2 and the handshake    *)
(* type shifted by 7; the entry is read from the bytes of the table by       *)
(* TLS13_HANDSHAKES_READ_GCC13_O2, or by S2N_CGCMT_TLS12_READ for TLS 1.2.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_conn_get_current_message_type"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the sign extension of a small 32-bit value, the address of the    *)
(* entry, an entry of the TLS 1.2 table from its bytes, the bound of the     *)
(* entries of the TLS 1.3 rows and the zero extension of the result.         *)
(* ------------------------------------------------------------------------- *)

let S2N_CGCMT_SX = prove
 (`!x:int32. val x < 2 EXP 31 ==> word_sx x:int64 = word(val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  MP_TAC(ISPEC `x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let S2N_CGCMT_ADDR = prove
 (`!b:int64 mn:int32 t:int32.
     val mn < 32
     ==> word_add (word_add b (word_shl (word_sx mn) 2))
                  (word_shl (word_zx t) 7) =
         word_add b (word(128 * val t + 4 * val mn))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(mn:int32) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_CGCMT_SX]] THEN
  REWRITE_TAC[word_zx; WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_CGCMT_TLS12_READ = prove
 (`!(m:(S,int64->byte)component) s b hs t k.
     read (m :> bytes(b,32768)) s = hs /\ t < 256 /\ k < 32
     ==> read (m :> bytes32(word_add b (word(128 * t + 4 * k)))) s =
         word(s2n_conn_tls12_handshake_entry_gcc13_O2 hs t k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BYTES32_WBYTES; s2n_conn_tls12_handshake_entry_gcc13_O2] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `32768`; `hs:num`;
                 `128 * t + 4 * k`; `s:S`]
          (INST_TYPE [`:32`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;

let S2N_CGCMT_ROW_BOUND = prove
 (`!t k. k < 32
         ==> EL k (tls13_handshake_row_gcc13_O2 t) <= APPLICATION_DATA`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
  REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]);;

let S2N_CGCMT_ZX = prove
 (`!n. n < 2 EXP 32 ==> word_zx (word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

(* Rewrite the assumption tm = t with ths (and only that assumption).        *)

let S2N_CGCMT_ASSUM_RULE_TAC tm ths =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = tm
    then ASSUME_TAC(REWRITE_RULE ths th) else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof, split on the state machine after the CSEL.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--2) THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (3--7) THEN
  S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (8--11) THEN
  ASM_CASES_TAC `sm:int32 = word 2` THEN
  FIRST_ASSUM(fun cth ->
    if concl cth = `sm:int32 = word 2` || concl cth = `~(sm:int32 = word 2)`
    then S2N_CGCMT_ASSUM_RULE_TAC `read X1 s11`
          [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0; cth]
    else NO_TAC) THEN
  ASM_REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THENL
   [(* TLS 1.3: tls13_handshakes *)
    SUBGOAL_THEN
     `read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word data_tls13_handshakes))
                           (word_shl (word_sx (mn:int32)) 2))
                 (word_shl (word_zx (htype:int32)) 7))) s11 =
      word(EL (val mn) (tls13_handshake_row_gcc13_O2 (val htype)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_CGCMT_ADDR] THEN
      MATCH_MP_TAC TLS13_HANDSHAKES_READ_GCC13_O2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (12--13) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CGCMT_ZX THEN
    MP_TAC(SPECL [`val(htype:int32)`; `val(mn:int32)`]
      S2N_CGCMT_ROW_BOUND) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    (* TLS 1.2: handshakes *)
    SUBGOAL_THEN
     `read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word data_handshakes))
                           (word_shl (word_sx (mn:int32)) 2))
                 (word_shl (word_zx (htype:int32)) 7))) s11 =
      word(s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_CGCMT_ADDR] THEN
      MATCH_MP_TAC S2N_CGCMT_TLS12_READ THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (12--13) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CGCMT_ZX THEN
    REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2; MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;
