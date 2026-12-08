(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the theorems of s2n_hsee_ee_sx_spec.ml for the two callbacks:   *)
(*                                                                           *)
(*  - S2N_HSEE_QUIC_SHOULD_SEND_X: the proof of the theorem of               *)
(*    s2n_quic_transport_params_should_send_spec.ml (the fields of the       *)
(*    connection from its bytes, the tail call of s2n_connection_is_quic_    *)
(*    enabled with the flags byte of the configuration in the state of the   *)
(*    call as its ghost) for the extended contract: the byte at config in    *)
(*    the state of the call is fflags by the fact about the region (xa,xl),  *)
(*    which the state of the call has with the contents xv as the entry      *)
(*    state has.                                                             *)
(*  - S2N_HSEE_ALPN_SEND_SX: the proof of S2N_ALPN_SEND_X_GCC13_O2_IMAGE_    *)
(*    SUBROUTINE_CORRECT of s2n_alpn_send_proof.ml (the tactics of that      *)
(*    file) for the contract with the slot of strlen: the slot read by the   *)
(*    stub of strlen in the state of the call is the slot of the entry       *)
(*    state, which is slf by the precondition (no hypothesis about the       *)
(*    environment).                                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_sx_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The should-send callback of the QUIC extension.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_QUIC_SHOULD_SEND_X = prove
 (S2N_HSEE_QUIC_SHOULD_SEND_X_STMT,
  let ex = S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_EXEC in
  let qe = S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `cfl:byte = word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled))` THEN
  ABBREV_TAC
   `cfg:int64 = word(cc DIV 2 EXP (8 * s2n_connection__config))` THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_extension_send_should_send_xcontract_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_QTPSS_FIELDS o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `cc:num`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC ex [1] THEN
  qe [`conn:int64`; `cfl:byte`; `cfg:int64`;
      `read (memory :> bytes8 cfg) s`; `pc:num`; `returnaddress:int64`] 2
  THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `bit 2 (cfl:byte)` THEN ASM_REWRITE_TAC[] THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) `fflags:byte`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s2:armstate`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The send callback of the ALPN extension.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ALPNSX_FIRST_TAC =
  SUBGOAL_THEN
   `~(val(conn:int64) = 0) /\ val(wc:int32) <= val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN S2N_ALPNS_ARITH_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_ALPNS_STEPS_TAC (1--10) THEN S2N_ADRP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (word pc) (word got_strlen))) s10 =
    slf`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_ALPNS_STEPS_TAC (11--13) THEN
  MAP_EVERY (fun m ->
    MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                  `s2n_connection__application_protocol:num`; m;
                  `s13:armstate`] S2N_ALPNS_READ_BYTES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
      ASM_REWRITE_TAC[]]
    THEN DISCH_TAC) [`n + 1`; `n:num`] THEN
  S2N_CALL_TAC "strlen" S2N_ALPN_SEND_GCC13_O2_EXEC
   [`word_add conn (word 2384):int64`; `n:num`;
    `N MOD 2 EXP (8 * (n + 1))`; `read X30 s`] 14 THEN
  S2N_ALPNS_STEPS_TAC (15--19) THEN
  FIRST_ASSUM(fun th -> if concl th = `n < 256`
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_ALPNS_AND255 th])
    else NO_TAC) THEN
  SUBGOAL_THEN `read (W1 :> bottom_16) s19 = word(n + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf;
                READ_SUBWORD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[S2N_ALPNS_W16];
    ALL_TAC] THEN
  ALL_TAC;;

let S2N_HSEE_ALPN_SEND_SX = prove
 (S2N_HSEE_ALPN_SEND_SX_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let strl,rest = CONJ_PAIR th in
    let nw,exi = CONJ_PAIR rest in
    LABEL_TAC "strlen" (REWRITE_RULE[s2n_alpns_strlen_contract] strl) THEN
    ASSUME_TAC nw THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_ALPNS_STRING exi)) THEN
  REWRITE_TAC[s2n_alpns_protocol_gcc13_O2] THEN
  ABBREV_TAC `n = s2n_alpns_length_gcc13_O2 cc` THEN
  ABBREV_TAC
   `N = cc DIV 2 EXP (8 * s2n_connection__application_protocol)` THEN
  REWRITE_TAC[s2n_hsee_send_sxcontract; s2n_hsee_send_error_sxcontract;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  REWRITE_TAC[s2n_alpns_tls_protocol_name_list; TLS_LIST_CLAUSES;
              APPEND_NIL; LENGTH_TLS_VECTOR; LENGTH_BYTELIST_OF_NUM;
              ARITH_RULE `2 + 1 + n = 3 + n`] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  S2N_ALPNSX_INS_TAC THEN
  S2N_HSEE_ALPNSX_FIRST_TAC THENL
   [(* The contract of success: the three writes *)
    S2N_ALPNS_W16_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN
    S2N_ALPNS_SECOND_TAC THEN
    S2N_ALPNS_W8_TAC `~(val(bsize:int32) < val(wc2:int32) + 1)` THEN
    S2N_ALPNSX_THIRD_TAC
     `~(val(bsize:int32) < val(wc3:int32) + val(word n:int32))` THEN
    ASM_CASES_TAC `word n:int32 = word 0` THENL
     [S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
      S2N_ALPNS_SUCCESS_TAC false;
      S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
      S2N_ALPNS_SUCCESS_TAC true];
    (* The contract of the error: the first writer that has no room *)
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THENL
     [S2N_ALPNS_W16_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN
      S2N_ALPNS_STEPS_TAC (21--27) THEN S2N_ALPNS_ERROR_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_W16_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN
    S2N_ALPNS_SECOND_TAC THEN
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 3` THENL
     [S2N_ALPNS_W8_TAC `val(bsize:int32) < val(wc2:int32) + 1` THEN
      S2N_ALPNS_STEPS_TAC (26--32) THEN S2N_ALPNS_ERROR_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_W8_TAC `~(val(bsize:int32) < val(wc2:int32) + 1)` THEN
    S2N_ALPNSX_THIRD_TAC
     `val(bsize:int32) < val(wc3:int32) + val(word n:int32)` THEN
    SUBGOAL_THEN `~(word n:int32 = word 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
      S2N_ALPNS_ARITH_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
    S2N_ALPNS_ERROR_TAC]);;
