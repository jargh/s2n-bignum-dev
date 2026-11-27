(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_set_early_data_state_spec.ml: the  *)
(* paths for a NULL conn (error report), the state already next, next above  *)
(* 5 and next 0 (error reports), and next from 1 to 5, split into its        *)
(* values, for which the entry of the table rodata_valid_previous_states of  *)
(* the image is loaded (S2N_CSEDS_TABLE, from the bytes of the image) and    *)
(* compared with the current state (the change made, or an error report      *)
(* that joins another one).                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_early_data_state_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_set_early_data_state"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The entries of the table, as 32-bit words in the image: for any state s   *)
(* with the image loaded, the six entries at pc + rodata_valid_previous_     *)
(* states + 4 i.                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CSEDS_BYTES32 = prove
 (`!(a:int64) n N k s.
     read (memory :> bytes(a,n)) s = N /\ k + 4 <= n
     ==> read (memory :> bytes32 (word_add a (word k))) s =
         word((N DIV 2 EXP (8 * k)) MOD 2 EXP 32)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes32; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 4 <= n ==> MIN (n - k) 4 = 4`]);;

let S2N_CSEDS_TABLE =
  let chunk = "rodata_valid_previous_states" in
  let base = layout chunk in
  let th1 = REWRITE_RULE
   [s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk; bytes_loaded;
    READ_BYTELIST_EQ_BYTES]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let th2 = UNDISCH(CONV_RULE (RAND_CONV
   (DEPTH_CONV LENGTH_CONV THENC REWRITE_CONV[] THENC
    REWRITE_CONV[num_of_bytelist] THENC DEPTH_CONV WORD_NUM_RED_CONV THENC
    NUM_REDUCE_CONV)) th1) in
  let n = snd(dest_pair(rand(rand(rand(rator(lhand(concl th2))))))) in
  let entry i =
    let th3 = SPECL [mk_comb(`word:num->int64`,
                       mk_binop `(+):num->num->num` `pc:num`
                        (mk_small_numeral base));
                     n; rand(concl th2); mk_small_numeral(4 * i);
                     `s:armstate`] S2N_CSEDS_BYTES32 in
    let th4 = MP th3 (CONJ th2 (EQT_ELIM(NUM_REDUCE_CONV
                (rand(lhand(concl th3)))))) in
    CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
               LAND_CONV(ONCE_DEPTH_CONV(REWR_CONV(GSYM WORD_ADD)))) th4 in
  CONV_RULE(REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV)
   (GEN_ALL(DISCH_ALL(end_itlist CONJ (map entry (0--5)))));;

(* ------------------------------------------------------------------------- *)
(* The conditions of the branches.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CSEDS_HI5 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 5:int32`] S2N_WORD_HI_LEMMA));;

let S2N_CSEDS_EQ = prove
 (`!a b:int32. val(word_sub a b) = 0 <=> a = b`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;

let S2N_CSEDS_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The path for next = k from 1 to 5, at the CBZ of step 9: the entry e of   *)
(* the table for k is loaded and compared with the current state.            *)
(* ------------------------------------------------------------------------- *)

let S2N_CSEDS_K_TAC =
  let ex = S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                              (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let table = [0; 0; 0; 1; 1; 3] in
  fun k ->
    let kt = mk_small_numeral k
    and et = mk_small_numeral (el k table) in
    SUBGOAL_THEN (subst [kt,`k:num`] `word_zx(x1:int64):int32 = word k`)
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
                ASSUME_TAC th) THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[s2n_early_data_transition_gcc13_O2;
                s2n_early_data_previous_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[EL; HD; TL; num_CONV `5`; num_CONV `4`; num_CONV `3`;
                num_CONV `2`; num_CONV `1`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    S2N_PC_TAC[] THEN
    MP_TAC(SPECL [`pc:num`; `s9:armstate`] S2N_CSEDS_TABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex [10] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (11--14) THEN
    ASM_CASES_TAC (subst [et,`e:num`] `val(cur:int32) = e`) THENL
     [SUBGOAL_THEN (subst [et,`e:num`] `cur:int32 = word e`) ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CSEDS_EQ] THEN run THEN
      S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
      SUBGOAL_THEN (subst [et,`e:num`] `~(cur:int32 = word e)`) ASSUME_TAC
      THENL
       [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CSEDS_EQ] THEN run THEN
      S2N_FINAL_TAC THEN CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                              (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `next:int32`; `cur:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [(* A NULL conn *)
    run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  S2N_CSEDS_VALS_TAC THEN S2N_WARG_TAC `next:int32` `x1:int64` THEN
  ARM_STEPS_TAC ex (1--6) THEN
  ASM_CASES_TAC `cur = word_zx(x1:int64):int32` THENL
   [(* The state is next already *)
    ASM_REWRITE_TAC[s2n_early_data_transition_gcc13_O2] THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CSEDS_EQ] THEN
    ARM_STEPS_TAC ex (7--9) THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CSEDS_EQ] THEN ARM_STEPS_TAC ex (7--8) THEN
  ASM_CASES_TAC `5 < val(word_zx(x1:int64):int32)` THENL
   [(* next above 5 *)
    ASM_SIMP_TAC[s2n_early_data_transition_gcc13_O2;
                 ARITH_RULE `5 < x ==> ~(x <= 5)`] THEN
    S2N_PC_TAC[S2N_CSEDS_HI5] THEN run THEN S2N_FINAL_TAC THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  S2N_PC_TAC[S2N_CSEDS_HI5] THEN ARM_STEPS_TAC ex [9] THEN
  ASM_CASES_TAC `val(word_zx(x1:int64):int32) = 0` THENL
   [(* next 0 *)
    ASM_REWRITE_TAC[s2n_early_data_transition_gcc13_O2; ARITH] THEN
    S2N_PC_TAC[] THEN run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* next from 1 to 5 *)
  SUBGOAL_THEN
   `val(word_zx(x1:int64):int32) = 1 \/ val(word_zx x1:int32) = 2 \/
    val(word_zx x1:int32) = 3 \/ val(word_zx x1:int32) = 4 \/
    val(word_zx x1:int32) = 5`
   (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   ((UNDISCH_TAC `~(5 < val(word_zx(x1:int64):int32))` THEN
     UNDISCH_TAC `~(val(word_zx(x1:int64):int32) = 0)` THEN ARITH_TAC) ::
    map S2N_CSEDS_K_TAC [1; 2; 3; 4; 5]));;
