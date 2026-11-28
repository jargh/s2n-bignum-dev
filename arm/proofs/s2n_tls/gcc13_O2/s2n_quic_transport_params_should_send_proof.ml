(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_quic_transport_params_should_send_spec.ml:    *)
(* the fields of the connection from its bytes, and the tail call of         *)
(* s2n_connection_is_quic_enabled, given as the flags of the configuration   *)
(* the byte at config in the state of the call (which is fflags by the       *)
(* assumption when the code reads it).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_quic_transport_params_should_send"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a byte and a 64-bit word of a region of memory with known         *)
(* contents, and the fields of the connection that the callee reads.         *)
(* ------------------------------------------------------------------------- *)

let S2N_QTPSS_READ_BYTES8 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 1 = MIN 1 1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_QTPSS_READ_BYTES64 = prove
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

let S2N_QTPSS_FIELDS = prove
 (`!(conn:int64) cc s.
     read (memory :> bytes(conn,s2n_connection_size)) s = cc
     ==> read (memory :> bytes8 conn) s =
         word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)) /\
         read (memory :> bytes64(word_add conn
                (word s2n_connection__config))) s =
         word(cc DIV 2 EXP (8 * s2n_connection__config))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                  `s2n_connection__quic_enabled:num`; `s:armstate`]
            S2N_QTPSS_READ_BYTES8) THEN
    REWRITE_TAC[WORD_ADD_0];
    MATCH_MP_TAC S2N_QTPSS_READ_BYTES64 THEN
    EXISTS_TAC `s2n_connection_size:num`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The proof: the branch, then the callee with the flags byte of the         *)
(* configuration in the state of the call as its ghost, and the cases of the *)
(* flags for the assumption about that byte.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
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
  REWRITE_TAC[s2n_extension_send_should_send_contract_gcc13_O2;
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
