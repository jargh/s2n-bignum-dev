(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The instance of the chain statements at the entry state of the handler    *)
(* of the ClientHello (s2n_hsl_ch_ghosts_spec.ml): the ghosts and the tactics*)
(* that introduce them.                                                      *)
(*                                                                           *)
(* The ghosts of s2n_establish_session and s2n_client_hello_recv are the     *)
(* contents of memory at the entry state s0, read by functions of the state. *)
(* S2N_HSL_CH_GHOST_PAIRS lists them as (variable, function of the state):   *)
(* the function of a ghost that is a function (an array of the data) takes   *)
(* the state and then the index; the pairs are ordered so that the function  *)
(* of a ghost mentions only ghosts that come before it (the pointer of the   *)
(* array of the extension types before the extension types). The variables   *)
(* are those of the statements; those of the contract keep their names but   *)
(* for the renamed ones of S2N_HSL_CH_INV (nw for n, cfgr for cfg, xvd for   *)
(* xv, regions0, heap_repr0 and live0 for regions, heap_repr and live, sp    *)
(* and ra for the stack pointer and the return address): a proof that        *)
(* applies the lemmas of the spec file to the contract introduces its        *)
(* variables with these names (X_GEN_TAC), as the ghost n (the count of the  *)
(* extension types) would otherwise clash with the window n of the contract. *)
(*                                                                           *)
(* S2N_HSL_CH_GHOST_TAC introduces the ghosts one after the other with       *)
(* GHOST_INTRO_TAC on a goal ensures arm P Q C: the precondition gets the    *)
(* equation f s = g for each pair. After ENSURES_INIT_TAC "s0" these are     *)
(* assumptions, and S2N_HSL_CH_GH_TAC proves from them the hypothesis GH     *)
(* (and ESGH) of the lemmas of the spec file: the equations of the           *)
(* precondition of the chains with the ghosts as left sides, the quantified  *)
(* ones for the arrays included (S2N_HSL_CH_GH_OF_EQS).                      *)
(*                                                                           *)
(* S2N_HSL_CH_ENTRY_TAC does the whole preamble on the statement of the      *)
(* lift: it introduces the (renamed) variables of the contract, unfolds      *)
(* s2n_hs_recv_contract_rep, introduces the variables of the invariant and   *)
(* its antecedent, the ghosts, and the state s0. S2N_HSL_CH_INV_AT st asl    *)
(* proves S2N_HSL_CH_INV at the state st from the assumptions asl of the     *)
(* goal, and S2N_HSL_CH_AT th st asl instantiates a lemma th of the spec     *)
(* file (S2N_HSL_CH_ESD (), S2N_HSL_CH_ES_ANTPRE (), S2N_HSL_CH_CHR_ANTPRE   *)
(* (), a group lemma) at the state st: its variables are those of the        *)
(* goal, and its antecedent (the invariant and the ghost equations that it   *)
(* uses) is proved from the assumptions. S2N_HSL_CH_AT_TAC adds the          *)
(* instance to the assumptions.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;

let S2N_HSL_CH_GHOST_PAIRS = s2n_hsl_ch_ghost_pairs;;

let S2N_HSL_CH_GHOST_TAC : tactic =
  MAP_EVERY (fun (v,f) -> GHOST_INTRO_TAC v f) s2n_hsl_ch_ghost_pairs;;

(* the equations f s = g of the pairs, beta reduced, at the state s *)
let s2n_hsl_ch_ghost_eqs =
  map (fun (v,f) ->
        let th = BETA_CONV (mk_comb(f,`s:armstate`)) in
        mk_eq(rand(concl th),v))
      s2n_hsl_ch_ghost_pairs;;

let S2N_HSL_CH_GH_OF_EQS_STMT =
  let body = mk_imp(list_mk_conj s2n_hsl_ch_ghost_eqs,
               list_mk_conj [list_mk_conj s2n_hsl_ch_gh;
                             list_mk_conj s2n_hsl_ch_es_gh]) in
  let vs = sort (fun a b -> fst(dest_var a) <= fst(dest_var b))
                (frees body) in
  list_mk_forall(vs,body);;

(* a ghost is replaced by its definition, from the last to the first; the   *)
(* equations of GH that constrain a ghost instead of defining one follow    *)
(* from word(val x) = x (the counts) and from the definition of the         *)
(* effective suite of s2n_set_cipher_as_server, at the version byte 0       *)
let S2N_HSL_CH_W0_NE_W30 = prove
 (`~((word 0:byte) = word 30)`, CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

let S2N_HSL_CH_GH_OF_EQS =
  let th = prove(S2N_HSL_CH_GH_OF_EQS_STMT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun eq -> SUBST_ALL_TAC(SYM eq)) (rev(CONJUNCTS th))) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN
    REWRITE_TAC[WORD_VAL; s2n_sca_eff_gcc13_O2; s2n_sca_effv_gcc13_O2;
                S2N_HSL_CH_W0_NE_W30]) in
  fun () -> th;;

(* GH /\ ESGH at the state st, from the ghost equations that GHOST_INTRO_TAC *)
(* leaves in the assumptions asl of the goal (after ENSURES_INIT_TAC "s0",   *)
(* st is the term s0); the ghosts are the variables of the pairs             *)
let S2N_HSL_CH_GH_AT (st:term) (asl:(string*thm)list) : thm =
  let th = INST [st,`s:armstate`] (SPEC_ALL (S2N_HSL_CH_GH_OF_EQS ())) in
  let eqs = conjuncts(fst(dest_imp(concl th))) in
  let beta = CONV_RULE(DEPTH_CONV BETA_CONV) in
  let prove_eq e =
    try snd(find (fun (_,a) -> aconv (concl a) e) asl)
    with Failure _ ->
      beta(snd(find (fun (_,a) -> aconv (concl(beta a)) e) asl)) in
  MP th (end_itlist CONJ (map prove_eq eqs));;

(* the tactic that proves the goal GH /\ ESGH at the state st *)
let S2N_HSL_CH_GH_TAC (st:term) : tactic =
  fun (asl,w) -> ACCEPT_TAC (S2N_HSL_CH_GH_AT st asl) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The invariant at the state st, and the instances of the lemmas.           *)
(* ------------------------------------------------------------------------- *)

(* the conjuncts of the assumptions (beta reduced ones included) *)
let s2n_hsl_ch_pool (asl:(string*thm)list) : thm list =
  let beta = CONV_RULE(DEPTH_CONV BETA_CONV) in
  flat(map (fun (_,a) ->
       let b = beta a in
       if aconv (concl a) (concl b) then CONJUNCTS a
       else CONJUNCTS a @ CONJUNCTS b) asl);;

(* a conjunction of facts of the pool, with the structure of tm *)
let rec s2n_hsl_ch_prove_conj (pool:thm list) (tm:term) : thm =
  if is_conj tm then
    CONJ (s2n_hsl_ch_prove_conj pool (lhand tm))
         (s2n_hsl_ch_prove_conj pool (rand tm))
  else
    try find (fun th -> aconv (concl th) tm) pool
    with Failure _ ->
      let s = string_of_term tm in
      failwith ("S2N_HSL_CH: no assumption for " ^
                String.sub s 0 (min 200 (String.length s)));;

let S2N_HSL_CH_INV_AT (st:term) (asl:(string*thm)list) : thm =
  let sv = `s:armstate` in
  let th = s2n_hsl_ch_prove_conj (s2n_hsl_ch_pool asl)
             (vsubst [st,sv] s2n_hsl_ch_inv_body) in
  (* the quantifiers of the definition are not in the order of the arguments *)
  let vs,_ = strip_forall(concl S2N_HSL_CH_INV) in
  let def = SPECL (map (fun v -> if v = sv then st else v) vs)
                  S2N_HSL_CH_INV in
  EQ_MP (SYM def) th;;

(* a lemma of the spec file (the invariant and ghost equations as            *)
(* antecedent) at the state st                                               *)
let S2N_HSL_CH_AT (th:thm) (st:term) (asl:(string*thm)list) : thm =
  let th1 = INST [st,`s:armstate`] (SPEC_ALL th) in
  let ant = fst(dest_imp(concl th1)) in
  let pool = [S2N_HSL_CH_INV_AT st asl] @
             CONJUNCTS(S2N_HSL_CH_GH_AT st asl) @
             s2n_hsl_ch_pool asl in
  MP th1 (s2n_hsl_ch_prove_conj pool ant);;

let S2N_HSL_CH_AT_TAC (th:unit->thm) (st:term) : tactic =
  fun (asl,w) -> ASSUME_TAC (S2N_HSL_CH_AT (th ()) st asl) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The preamble of the lift: from the statement of the contract             *)
(* (S2N_HSL_CH_RECV_CONTRACT_STMT) to the goal ensures arm P Q C with the    *)
(* ghosts and the state s0.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_ENTRY_TAC : tactic =
  MAP_EVERY X_GEN_TAC (map (vsubst s2n_hsl_ch_ren2) s2n_hsl_ch_cvars) THEN
  DISCH_TAC THEN
  CONV_TAC(REWRITE_CONV[s2n_hs_recv_contract_rep] THENC
           DEPTH_CONV BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC
    (map (vsubst s2n_hsl_ch_ren2) s2n_hsl_ch_ivars) THEN
  DISCH_TAC THEN
  S2N_HSL_CH_GHOST_TAC THEN
  ENSURES_INIT_TAC "s0";;
