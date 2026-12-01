(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contract hypotheses of committed specs discharged for concrete callees    *)
(* from the proved theorems of those callees (1).                            *)
(*                                                                           *)
(* - s2n_timer_clock_contract_gcc13_O2 (s2n_timer_start_spec.ml) for the     *)
(*   library's default clock s2n_default_monotonic_clock, whose own region   *)
(*   (fr,frl) is errno (eloc,4), when the environment (ea,el) contains the   *)
(*   GOT slot of clock_gettime and fixes it (its contents ev give the slot). *)
(* - The callback contracts of the extension types for the pre_shared_key    *)
(*   extension: s2n_extension_send_should_send_contract_gcc13_O2 for         *)
(*   s2n_server_psk_should_send (true when the chosen PSK pointer of the     *)
(*   connection is not NULL), the extended send contracts                    *)
(*   s2n_extension_send_send_xcontract_gcc13_O2 and _send_error_xcontract    *)
(*   for s2n_server_psk_send (the 2 bytes of the index of the chosen PSK),  *)
(*   for a stuffer outside the connection or its handshake.io (ins), and     *)
(*   s2n_extension_is_missing_if_missing_contract_gcc13_O2 for              *)
(*   s2n_client_psk_is_missing (an error exactly when early data was         *)
(*   requested), for any region (wa,wl), which it does not change.          *)
(* - The extended send contracts, for any ins, for the send callbacks whose  *)
(*   code is only MOV w0,#0 and RET (no data): s2n_server_name_send and      *)
(*   s2n_server_early_data_indication_send (whose theorems give only the     *)
(*   contracts for a stuffer outside the connection) and                     *)
(*   s2n_extension_send_noop (by its two steps).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_default_monotonic_clock_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_psk_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_psk_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_psk_is_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_default_monotonic_clock"; "got_clock_gettime";
   "s2n_server_psk_should_send"; "s2n_server_psk_send";
   "s2n_client_psk_is_missing"; "s2n_server_name_send";
   "s2n_server_early_data_indication_send"; "s2n_extension_send_noop";
   "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__psk_params__chosen_psk_wire_index";
   "s2n_connection__early_data_state"; "s2n_connection_size";
   "S2N_ERR_STUFFER_IS_FULL"; "S2N_ERR_UNSUPPORTED_EXTENSION"];;

let S2N_CD1_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_server_psk_should_send"; "s2n_server_psk_send";
    "s2n_client_psk_is_missing"; "s2n_server_name_send";
    "s2n_server_early_data_indication_send"; "s2n_extension_send_noop"];;

(* ------------------------------------------------------------------------- *)
(* A region is contained in itself; the bytes and words of a region with     *)
(* known contents (as S2N_SV_READ_BYTES32 of                                 *)
(* s2n_extension_send_supported_versions_proof.ml).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CD1_CONTAINED_REFL = prove
 (`!(x:int64) n. contained (x,n) (x,n)`,
  REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES;
              LE_REFL]);;

let S2N_CD1_READ_BYTES16 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 2 <= n
     ==> read (memory :> bytes16(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_16; ARITH_RULE `16 = 8 * 2`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 2 = MIN 2 2` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CD1_READ_BYTES32 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 4 <= n
     ==> read (memory :> bytes32(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 4 = MIN 4 4` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CD1_READ_BYTES64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

(* The fact about the bytes cc of the connection at s0, for a field read    *)

let S2N_CD1_FIELD_TAC rule k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cc:num` then
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       k; `s0:armstate`] rule in
      let ant = lhand(concl th1) in
      ASSUME_TAC(MP th1 (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(rand ant)))))
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The default monotonic clock as the clock of s2n_timer_start and           *)
(* s2n_timer_elapsed. Its frame (errno, the 8 bytes of the time and 48 bytes *)
(* of stack) is within that of the contract for (fr,frl) = (eloc,4).        *)
(* ------------------------------------------------------------------------- *)

let S2N_CD1_TIMER_CLOCK_DEFAULT = prove
 (`!pc cgf eloc ea el ev ctx.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     s2n_default_monotonic_clock_clock_gettime_contract cgf eloc ea el ev /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_clock_gettime))) s =
              cgf) /\
     contained (word(pc + got_clock_gettime),8) (ea,el)
     ==> s2n_timer_clock_contract_gcc13_O2
          (word(pc + s2n_default_monotonic_clock)) 256 pc ea el ev eloc 4
          ctx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_timer_clock_contract_gcc13_O2; ALL] THEN
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `returnaddress:int64`; `stackpointer:int64`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:int64 m. nonoverlapping (a,m) (ea:int64,el)
                ==> nonoverlapping (a,m)
                     (word(pc + got_clock_gettime):int64,8)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `ea:int64`; `el:num`] THEN
    ASM_REWRITE_TAC[S2N_CD1_CONTAINED_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word 256),256)
                   (word(pc + got_clock_gettime):int64,8) /\
    nonoverlapping (eloc:int64,4) (word(pc + got_clock_gettime):int64,8)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`out:int64`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `cgf:int64`; `eloc:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `word_sub stackpointer (word 48):int64 =
      word_add (word_sub stackpointer (word 256)) (word 208)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC;
    REPEAT GEN_TAC THEN BETA_TAC THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* s2n_server_psk_should_send: the C bool of the chosen PSK pointer.         *)
(* ------------------------------------------------------------------------- *)

let S2N_CD1_SERVER_PSK_SHOULD_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc.
     s2n_extension_send_should_send_contract_gcc13_O2
      (word(pc + s2n_server_psk_should_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (~(word(cc DIV 2 EXP (8 * s2n_connection__psk_params__chosen_psk)):
         int64 = word 0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_should_send_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_CD1_FIELD_TAC S2N_CD1_READ_BYTES64
   `s2n_connection__psk_params__chosen_psk:num` THEN
  MP_TAC(SPECL
   [`conn:int64`;
    `word(cc DIV 2 EXP (8 * s2n_connection__psk_params__chosen_psk)):
     int64`; `pc:num`; `returnaddress:int64`]
   S2N_SERVER_PSK_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC S2N_CD1_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* s2n_server_psk_send: the 2 bytes of the index of the chosen PSK (a field *)
(* of the bytes cc), for a stuffer outside the connection or its            *)
(* handshake.io, or S2N_ERR_STUFFER_IS_FULL if they do not fit.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CD1_SEND_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC];;

let S2N_CD1_PSK_SEND_CALL_TAC =
  ENSURES_INIT_TAC "s0" THEN
  S2N_CD1_FIELD_TAC S2N_CD1_READ_BYTES16
   `s2n_connection__psk_params__chosen_psk_wire_index:num` THEN
  MP_TAC(SPECL [`conn:int64`; `out:int64`;
    `word(cc DIV 2 EXP
       (8 * s2n_connection__psk_params__chosen_psk_wire_index)):int16`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_SERVER_PSK_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD1_EXEC "s1";;

let S2N_CD1_SERVER_PSK_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc.
     s2n_extension_send_send_xcontract_gcc13_O2
      (word(pc + s2n_server_psk_send)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc
      (tls_u16(word(cc DIV 2 EXP
         (8 * s2n_connection__psk_params__chosen_psk_wire_index))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2; LENGTH_TLS_U16] THEN
  S2N_CD1_SEND_INTRO_TAC THEN
  SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 2)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_CD1_PSK_SEND_CALL_TAC THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let S2N_CD1_SERVER_PSK_SEND_ERROR = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc.
     s2n_extension_send_send_error_xcontract_gcc13_O2
      (word(pc + s2n_server_psk_send)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc
      (tls_u16(word(cc DIV 2 EXP
         (8 * s2n_connection__psk_params__chosen_psk_wire_index))))
      S2N_ERR_STUFFER_IS_FULL`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_error_xcontract_gcc13_O2;
              LENGTH_TLS_U16] THEN
  S2N_CD1_SEND_INTRO_TAC THEN
  S2N_CD1_PSK_SEND_CALL_TAC THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_psk_is_missing: the error S2N_ERR_UNSUPPORTED_EXTENSION        *)
(* exactly when the state of early data in the bytes cc is 1 (requested);    *)
(* the region (wa,wl) keeps its contents.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CD1_PSK_IS_MISSING_CALL_TAC =
  ENSURES_INIT_TAC "s0" THEN
  S2N_CD1_FIELD_TAC S2N_CD1_READ_BYTES32
   `s2n_connection__early_data_state:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `word(cc DIV 2 EXP (8 * s2n_connection__early_data_state)):int32 =
    eds`]) THEN
  MP_TAC(SPECL [`conn:int64`; `eds:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] S2N_CLIENT_PSK_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD1_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CD1_CLIENT_PSK_IS_MISSING = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc wa wl cw.
     s2n_extension_is_missing_if_missing_contract_gcc13_O2
      (word(pc + s2n_client_psk_is_missing)) 256 pc
      tga mmf msf tlsb ea el ev conn cc wa wl cw
      (~(word(cc DIV 2 EXP (8 * s2n_connection__early_data_state)):int32 =
         word 1))
      cw S2N_ERR_UNSUPPORTED_EXTENSION`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `eds = word(cc DIV 2 EXP (8 * s2n_connection__early_data_state)):int32`
  THEN
  ASM_CASES_TAC `eds:int32 = word 1` THEN ASM_REWRITE_TAC[] THEN
  S2N_CD1_PSK_IS_MISSING_CALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The send callbacks whose code is MOV w0,#0 and RET: success with no data  *)
(* (the cursors are those of the stuffer, and the high water mark is at      *)
(* least the write cursor), and no error case (it would need the write       *)
(* cursor beyond the size), for a stuffer anywhere (ins).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CD1_NODATA_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2;
              s2n_extension_send_send_error_xcontract_gcc13_O2;
              LENGTH; ADD_CLAUSES; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
  THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC S2N_CD1_EXEC (1--2) THEN
    S2N_FINAL_TAC THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bytelist_clauses] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MAX b a = b`; WORD_VAL];
    MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC];;

let S2N_CD1_SERVER_NAME_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc err.
     s2n_extension_send_send_xcontract_gcc13_O2
      (word(pc + s2n_server_name_send)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc [] /\
     s2n_extension_send_send_error_xcontract_gcc13_O2
      (word(pc + s2n_server_name_send)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc [] err`,
  S2N_CD1_NODATA_TAC);;

let S2N_CD1_SERVER_EARLY_DATA_INDICATION_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc err.
     s2n_extension_send_send_xcontract_gcc13_O2
      (word(pc + s2n_server_early_data_indication_send)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc [] /\
     s2n_extension_send_send_error_xcontract_gcc13_O2
      (word(pc + s2n_server_early_data_indication_send)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc [] err`,
  S2N_CD1_NODATA_TAC);;

let S2N_CD1_EXTENSION_SEND_NOOP = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc err.
     s2n_extension_send_send_xcontract_gcc13_O2
      (word(pc + s2n_extension_send_noop)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc [] /\
     s2n_extension_send_send_error_xcontract_gcc13_O2
      (word(pc + s2n_extension_send_noop)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc [] err`,
  S2N_CD1_NODATA_TAC);;
