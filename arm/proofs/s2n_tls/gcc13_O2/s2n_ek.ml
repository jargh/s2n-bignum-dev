(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The "errno kept" variants (EK) of the statements of the image functions.  *)
(*                                                                           *)
(* The frames of the statements of this directory contain the thread-local   *)
(* block (tlsb, libs2n_tls_size) on every path, and their postconditions say *)
(* nothing about the error code s2n_errno (the 32-bit word at tlsb +         *)
(* tls_s2n_errno) on the paths that succeed. A caller that has set the code  *)
(* and then calls such a function (s2n_read_full_record: the code of the     *)
(* failed receive, then s2n_stuffer_copy or s2n_recv_in_init) therefore      *)
(* cannot say what the code is afterwards, although the code of the callee   *)
(* never writes it on those paths. The EK variant of a statement is the      *)
(* statement with one more ghost e0 (the last of the quantified variables),  *)
(* the precondition conjunct                                                 *)
(*                                                                           *)
(*     read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s = e0   *)
(*                                                                           *)
(* (the last conjunct of the precondition) and the postcondition conjunct    *)
(*                                                                           *)
(*     success ==> read (memory :> bytes32(word_add tlsb                     *)
(*                        (word tls_s2n_errno))) s = e0                      *)
(*                                                                           *)
(* (the last conjunct of the postcondition); nothing else changes: the       *)
(* hypotheses and the frame are those of the statement, so that the          *)
(* statement follows from its EK variant (ek_discharge below) and a user of  *)
(* the variant keeps the frame reasoning of the original.                    *)
(*                                                                           *)
(* The functions ek_variant_gen and its instances handle the statements of   *)
(* the form                                                                  *)
(*                                                                           *)
(*     !v1 ... vn. hyps ==> ensures arm (\s. pre) (\s. post) frame           *)
(*                                                                           *)
(* (the bound variable of pre and post is s) where one of the variables vi   *)
(* is tlsb:int64, the address of the thread-local block that the hypotheses  *)
(* and the frame use:                                                        *)
(*                                                                           *)
(*  - ek_variant:       a result in X0 that is word 0 on success (int, as    *)
(*                      most of the functions: -1 is the failure);           *)
(*  - ek_variant_w0:    the same for a result in W0;                         *)
(*  - ek_variant_void:  no result (the code is kept on every path);          *)
(*  - ek_variant_gen (Some c): any other success condition c (a term in the  *)
(*                      state variable s of the statement or none: for       *)
(*                      s2n_ensure_memmove_trace, which returns dst and      *)
(*                      NULL after the error report, c is                    *)
(*                      ~(dst = word 0 \/ src = word 0)).                    *)
(*                                                                           *)
(* The ghost is called e0:int32 (a variant name if the statement has a       *)
(* variable e0 already). ek_discharge proves the statement itself from its   *)
(* EK variant (the theorem of the variant, assumed or proved: its            *)
(* hypotheses stay), for the hypotheses of a link.                           *)
(*                                                                           *)
(* ek_add_post adds a conjunct to the postcondition of a statement or to the *)
(* body of a contract and nothing else, for the variants whose clause is not *)
(* the kept code (the error blinding: the code afterwards is the one at the  *)
(* call or is not ignored by the blinding); ek_post_discharge proves the     *)
(* statement from such a variant.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "tls_s2n_errno");;

(* ------------------------------------------------------------------------- *)
(* The code s2n_errno at the thread-local block tlsb in the state s.         *)
(* ------------------------------------------------------------------------- *)

let ek_errno tlsb s =
  vsubst [tlsb,`tlsb:int64`; s,`s:armstate`]
   `read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s`;;

(* ------------------------------------------------------------------------- *)
(* The variant of a statement; succ is the success condition (a term in the  *)
(* variable s:armstate) or None.                                             *)
(* ------------------------------------------------------------------------- *)

let ek_variant_gen (succ:term option) (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let f,args = strip_comb ens in
  if length args <> 4 || not(is_const f && fst(dest_const f) = "ensures")
  then failwith "ek_variant: not an ensures statement" else
  let tlsb =
    try find (fun v -> v = `tlsb:int64`) vs
    with Failure _ -> failwith "ek_variant: no variable tlsb:int64" in
  let e0 = variant (vs @ variables stmt) `e0:int32` in
  let sp,pb = dest_abs(el 1 args) and sq,qb = dest_abs(el 2 args) in
  let pre' = mk_abs(sp,mk_conj(pb,mk_eq(ek_errno tlsb sp,e0))) in
  let kept = mk_eq(ek_errno tlsb sq,e0) in
  let ext = match succ with
      None -> kept
    | Some c -> mk_imp(vsubst [sq,`s:armstate`] c,kept) in
  let post' = mk_abs(sq,mk_conj(qb,ext)) in
  list_mk_forall(vs @ [e0],
    mk_imp(hyp,list_mk_comb(f,[el 0 args; pre'; post'; el 3 args])));;

let ek_variant = ek_variant_gen (Some `read X0 s = word 0`);;
let ek_variant_w0 = ek_variant_gen (Some `read W0 s = word 0`);;
let ek_variant_void = ek_variant_gen None;;

(* ------------------------------------------------------------------------- *)
(* A conjunct (f s) appended to the postcondition of a statement or of the   *)
(* body of a contract (!v1..vn. hyps ==> ensures arm pre (\s. post) frame),  *)
(* with s the variable of the postcondition: for the variants that need a    *)
(* clause of their own (the error blinding, whose ghost e is the code at the *)
(* call), see s2n_connection_apply_error_blinding_ek_spec.ml.               *)
(* ------------------------------------------------------------------------- *)

let ek_add_post (f:term->term) (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 4 || not(is_const c && fst(dest_const c) = "ensures")
  then failwith "ek_add_post: not an ensures statement" else
  let sq,qb = dest_abs(el 2 args) in
  list_mk_forall(vs,
    mk_imp(hyp,list_mk_comb(c,[el 0 args; el 1 args;
                               mk_abs(sq,mk_conj(qb,f sq)); el 3 args])));;

(* ------------------------------------------------------------------------- *)
(* The statement from its EK variant: for a state s that satisfies the       *)
(* precondition, the instance of the variant for e0 = the code at s.         *)
(* ek_discharge th, for th = |- !v1..vn e0. hyps ==> ensures arm (\s. pre /\ *)
(* errno = e0) (\s. post /\ ext) frame, is |- !v1..vn. hyps ==> ensures arm  *)
(* (\s. pre) (\s. post) frame.                                               *)
(* ------------------------------------------------------------------------- *)

let EK_ENSURES_GHOST = prove
 (`!(step:S->S->bool) (P:S->bool) (Q:S->bool) (R:E->S->bool) (C:S->S->bool)
     (g:S->E).
     (!e. ensures step (\s. P s /\ g s = e) (\s. Q s /\ R e s) C)
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:S` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(g:S->E) s`; `s:S`]) THEN
  ASM_REWRITE_TAC[BETA_THM] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  SIMP_TAC[]);;

let ek_discharge th =
  let vs,bod = strip_forall (concl th) in
  let e0 = last vs and vs0 = butlast vs in
  let hyp,ens = dest_imp bod in
  let args = snd(strip_comb ens) in
  let sp,pb = dest_abs(el 1 args) and sq,qb = dest_abs(el 2 args) in
  let pre0,eq0 = dest_conj pb and post0,ext = dest_conj qb in
  let inst = ISPECL [el 0 args; mk_abs(sp,pre0); mk_abs(sq,post0);
                     mk_abs(e0,mk_abs(sq,ext)); el 3 args;
                     mk_abs(sp,lhand eq0)] EK_ENSURES_GHOST in
  let inst' = CONV_RULE(DEPTH_CONV BETA_CONV) inst in
  let th1 = UNDISCH(SPEC e0 (SPECL vs0 th)) in
  GENL vs0 (DISCH hyp (MP inst' (GEN e0 th1)));;

(* ------------------------------------------------------------------------- *)
(* The statement from a variant with one more postcondition conjunct and no  *)
(* other change (ek_add_post: the error blinding): the conjunct is dropped.  *)
(* ------------------------------------------------------------------------- *)

let ek_post_discharge (th:thm) : thm =
  let vs,bod = strip_forall (concl th) in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  let sq,qb = dest_abs(el 2 args) in
  let goal = list_mk_forall(vs,
    mk_imp(hyp,list_mk_comb(c,[el 0 args; el 1 args;
                               mk_abs(sq,lhand qb); el 3 args]))) in
  prove(goal,
    MAP_EVERY X_GEN_TAC vs THEN DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC (el 2 args) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT;
      MP_TAC(SPECL vs th) THEN ASM_REWRITE_TAC[]]);;
