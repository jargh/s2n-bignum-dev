(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_name_should_send_spec.ml: the fields   *)
(* of the connection from its bytes, and the three paths, split before the   *)
(* calls of s2n_handshake_type_check_flag on the bits of the handshake type: *)
(* the flag server_name_used clear (no call), FULL_HANDSHAKE set (one call)  *)
(* and FULL_HANDSHAKE clear (two calls, the result the negation of the       *)
(* second one).                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_name_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_name_should_send"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a 32-bit word of a region of memory with known contents, the two  *)
(* fields that the code reads, bit 5 of the first one as a bit of its low    *)
(* byte, and the tests of the flags as bits.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SNSS_READ_BYTES32 = prove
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

let S2N_SNSS_FIELDS = prove
 (`!(conn:int64) cc s.
     read (memory :> bytes(conn,s2n_connection_size)) s = cc
     ==> read (memory :> bytes32 conn) s =
         word(cc DIV 2 EXP (8 * s2n_connection__server_name_used)) /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__handshake__handshake_type))) s =
         word(cc DIV 2 EXP (8 * s2n_connection__handshake__handshake_type))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                  `s2n_connection__server_name_used:num`; `s:armstate`]
            S2N_SNSS_READ_BYTES32) THEN
    REWRITE_TAC[WORD_ADD_0];
    MATCH_MP_TAC S2N_SNSS_READ_BYTES32 THEN
    EXISTS_TAC `s2n_connection_size:num`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SNSS_BIT5 = prove
 (`!n. bit 5 (word n:int32) <=> bit 5 (word n:byte)`,
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_SNSS_FLAGS = prove
 (`!h:int32. (word_and (word 2) h = word 0 <=> ~bit 1 h) /\
             (word_and (word 1) h = word 0 <=> ~bit 0 h)`,
  GEN_TAC THEN CONJ_TAC THEN BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_EXEC in
  let cf = S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  (* The flag n in W1 at the call at step k, and the call                 *)
  let call k n =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let flag = mk_comb(`word:num->int32`,mk_small_numeral n) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`; flag,`f:int32`] `read W1 s = f`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    cf [`conn:int64`; flag; `ht:int32`; `pc:num`; `read X30 s`] k THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_SNSS_FLAGS]) in
  let fin =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    CONV_TAC WORD_REDUCE_CONV in
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM S2N_SNSS_BIT5] THEN
  ABBREV_TAC
   `snu:int32 = word(cc DIV 2 EXP (8 * s2n_connection__server_name_used))`
  THEN
  ABBREV_TAC
   `ht:int32 =
    word(cc DIV 2 EXP (8 * s2n_connection__handshake__handshake_type))` THEN
  REWRITE_TAC[s2n_extension_send_should_send_contract_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SNSS_FIELDS o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `cc:num`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `bit 5 (snu:int32)` THEN
  ARM_STEPS_TAC ex (1--8) THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THENL
   [ALL_TAC; ARM_STEPS_TAC ex (9--12) THEN fin] THEN
  ARM_STEPS_TAC ex (9--10) THEN
  ASM_CASES_TAC `bit 1 (ht:int32)` THEN call 11 2 THENL
   [(* FULL_HANDSHAKE: the result 1 of the first call *)
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `bit 1 (ht:int32)`]) THEN
    ARM_STEPS_TAC ex (12--17) THEN fin;
    (* Otherwise the negation of the result of the second call *)
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~bit 1 (ht:int32)`]) THEN
    ARM_STEPS_TAC ex (12--16) THEN call 17 1 THEN
    ARM_STEPS_TAC ex (18--24) THEN fin]);;
