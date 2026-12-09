(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TACTICS of the label lemmas of s2n_negotiate_impl (the S2N_IMR_       *)
(* prefix), shared by the proofs of the read pass, the loop and the tails    *)
(* from the middle of the loop: the start of a label lemma, the application  *)
(* of a label lemma at the current state, the head of the invariant at a     *)
(* later state and the blindness of the invariant to the frame of a pass.    *)
(* They extend s2n_imr_lib.ml with what depends on the statements of the     *)
(* read pass (s2n_negotiate_impl_read_spec.ml).                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lib.ml";;

(* the start of a label lemma: the environment of the function, the ghosts   *)
(* of the caller, the initial state with the facts of the image and the      *)
(* stack slots                                                               *)
let S2N_IMR_LAB_START_TAC (ghosts:tactic) =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN REWRITE_TAC[s2n_imw_regs] THEN ghosts THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_SLOTS_TAC THEN S2N_IMW_CONTRACTS_TAC;;

(* the start of a label lemma before X26 and X27 are set *)
let S2N_IMR_LAB_START0_TAC (ghosts:tactic) =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN REWRITE_TAC[s2n_imr_regs0_def] THEN ghosts THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_SLOTS_TAC THEN S2N_IMW_CONTRACTS_TAC;;

(* the application of a label lemma at the current state (the state after   *)
(* the step n - 1): the lemma goes to the end of the iteration, with the     *)
(* postcondition s2n_imr_rpost. This is S2N_IMW_T_CONT_TAC with the          *)
(* registers of the labels before X26 and X27 are set (s2n_imr_regs0) also   *)
(* unfolded                                                                  *)
let S2N_IMR_T_CONT_TAC (execth,subth) =
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_IMW_G_IDEMPOT_TAC THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC th1) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN
      REWRITE_TAC[s2n_imw_regs; s2n_imr_regs0_def; WORD_VAL] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      RULE_ASSUM_TAC(fun th ->
        if has_const_named "s2n_imw_regs" (concl th) ||
           has_const_named "s2n_imr_regs0" (concl th)
        then REWRITE_RULE[s2n_imw_regs; s2n_imr_regs0_def] th else th) THEN
      S2N_IMW_NORM_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "T_SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    S2N_IMW_G_ALLOC_REBASE_TAC sv sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER);;

(* the invariant of the drivers at the state sn from the blindness fact and  *)
(* the nothing-in-flight fact of the ghost state gt                          *)
let S2N_IMR_HEAD_AT2_TAC (sn:string) (gt:term) =
  W(fun (asl,w) ->
    let sv = mk_var(sn,`:armstate`) in
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) && rand(concl th) = sv) asl) in
    let fl = snd(find (fun (_,th) ->
      concl th = vsubst [gt,`g:tls_ghost`] `tls_g_fl g = []`) asl) in
    ASSUME_TAC(PURE_REWRITE_RULE[GSYM s2n_drv_head] (CONJ fl inv)));;

(* the blindness of the invariant to the frame of the iteration, for the     *)
(* head h, g at s0                                                           *)
let S2N_IMR_BLIND_INV_TAC (ht:term) (gt:term) =
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_INV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",gt; "h",ht]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_inv")];;
