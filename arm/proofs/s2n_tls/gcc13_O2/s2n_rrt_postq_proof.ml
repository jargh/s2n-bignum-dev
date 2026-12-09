(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the proof of S2N_RRT_POSTQ   *)
(* (s2n_rrt_stmts_spec.ml), the postcondition of the heap-aware callee (T2)  *)
(* at the state after the call, with its frame, gives the postcondition of   *)
(* the piece.                                                                *)
(*                                                                           *)
(* The status of the record is 0 at the entry (the head invariant), so the   *)
(* first case of the postcondition of T2 is excluded. The proof is by the    *)
(* cases of the rest (the six statements of s2n_rrt_outcomes_spec.ml, each   *)
(* the outcome of the driver for its case): the allocation of the input      *)
(* buffer fails; otherwise the m bytes read (existentially) and the header   *)
(* is incomplete, or rejected, the fragment is incomplete, or the record is  *)
(* complete and the call fails or succeeds. What the frame of the callee     *)
(* keeps of the state of the driver (the code, the data, the saved words and *)
(* registers: S2N_RRT_AFTER) gives the part of the postcondition that does   *)
(* not depend on the case, by the equations of the postcondition and of the  *)
(* state at the entry (chains of equations).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_outcomes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_frame_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_helpers.ml";;

(* ------------------------------------------------------------------------- *)
(* The facts that the frame of the callee keeps (S2N_RRT_AFTER) and the      *)
(* closing of the part "after" of the postcondition.                         *)
(* ------------------------------------------------------------------------- *)

let rrt_pq_after_th asl =
  let get t = rrt_pq_asm_of t asl in
  let hy = rrt_pq_asm_of s2n_rio_hyps asl in
  let envf = rrt_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
  let cbw_le = rrt_cbw_le_of hy in
  let side = map get (conjuncts rrt_side_tm) in
  let ok = el 0 side and exconn = el 1 side and exp = el 2 side
  and seqp_c = el 3 side and mac_c = el 4 side in
  let bl = rand(concl ok) in
  let eqv n = rrt_pq_asm_eq_of (rrt_t2v n) asl in
  let n1 = get (rrt_parse "~(isv = word 1)") in
  let frame = get rrt_t2frame_ss in
  let fr' = REWRITE_RULE [n1; eqv "regions2"; eqv "sp2"; eqv "skh";
                          eqv "ssl2"; eqv "rt"] frame in
  let inst = MP (SPECL [`pc:num`; `sk:num`; `cbw:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; bl; `conn:int64`; rrt_t2v "p";
        rrt_t2v "seqp"; rrt_t2v "mac"] S2N_RRT_AFTER)
    (end_itlist CONJ [el 0 envf; el 1 envf; el 2 envf; cbw_le; exconn; exp;
                      seqp_c; mac_c; ok]) in
  let inst' = REWRITE_RULE [MAP] inst in
  rrt_pq_flatc (MP (SPECL [`s:armstate`; `s':armstate`] inst') fr');;

(* the proof of the goal: the conjuncts of the part after by chains of       *)
(* equations (the postcondition has Q0 for the PC), then the outcome         *)

let rrt_pq_close asl (w:term) (outcome:thm) : thm =
  let after = rrt_pq_after_th asl in
  let known = filter (fun th -> is_eq(concl th)) (map snd asl @ after) in
  let loaded' =
    MP (hd after)
       (snd(find (fun (_,th) ->
                   rrt_pq_has_const "aligned_bytes_loaded" (concl th) &&
                   not (is_imp(concl th))) asl)) in
  let cs = conjuncts w in
  let n = length cs in
  end_itlist CONJ (List.mapi (fun i c ->
    if i = n - 1 then
      (if is_disj c then
         (let (l,r) = dest_disj c in
          let oc = concl outcome in
          if aconv oc l then DISJ1 outcome r else DISJ2 l outcome)
       else outcome)
    else if rrt_pq_has_const "aligned_bytes_loaded" c then loaded'
    else (let (l,r) = dest_eq c in rrt_pq_chain known l r 4)) cs);;

(* ------------------------------------------------------------------------- *)
(* The setup: the hypotheses, the facts of the head, the environment, the    *)
(* status of the record 0 and the postcondition without its first case.      *)
(* ------------------------------------------------------------------------- *)

let rrt_pq_setup_tac : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
   let hy = CONJUNCT1 th in
   let r1 = CONJUNCT2 th in
   let mid = CONJUNCT1 r1 in
   let r2 = CONJUNCT2 r1 in
   let defs = CONJUNCT1 r2 in
   let r3 = CONJUNCT2 r2 in
   let t2h = CONJUNCT1 r3 in
   let r4 = CONJUNCT2 r3 in
   let side = CONJUNCT1 r4 in
   let r5 = CONJUNCT2 r4 in
   let post = CONJUNCT1 r5 and frame = CONJUNCT2 r5 in
   let head = find (fun t -> rrt_pq_has_const "s2n_drv_head" (concl t))
                   (rrt_pq_flatc mid) in
   let ties = rrt_pq_flatc (MATCH_MP S2N_RRS_HEAD_TIES head) in
   let envf = rrt_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
   let isv0 =
     MP (MP (SPECL (s2n_rio_vars @ [`s:armstate`]) S2N_RRT_ISV0) hy) mid in
   let isv_is0 = TRANS (rrt_pq_def_of defs "isv") isv0 in
   let n1 = rrt_pq_prove [("a",isv_is0)] `~(isv = word 1:int32)`
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV) in
   let post1 = REWRITE_RULE [n1] post in
   MAP_EVERY ASSUME_TAC ([hy; mid] @ rrt_pq_flatc mid @ rrt_pq_flatc defs @
                         rrt_pq_flatc t2h @ rrt_pq_flatc side @ ties @
                         envf @ [isv0; n1] @ rrt_pq_flatc post1 @ [frame]));;

(* ------------------------------------------------------------------------- *)
(* An outcome: the statement instantiated by the facts of the assumptions,   *)
(* and the goal closed.                                                      *)
(* ------------------------------------------------------------------------- *)

let rrt_pq_outcome_tac (stmt:thm) : tactic =
  W(fun (asl,w) ->
    let inst = SPEC_ALL stmt in
    let outcome =
      MP inst (rrt_pq_prove_conj asl (fst(dest_imp(concl inst)))) in
    ACCEPT_TAC (rrt_pq_close asl w outcome));;

(* the branch of the conditionals of the assumptions with the condition c   *)
(* when the case fact (c or its negation) is an assumption: the facts of    *)
(* the branch become assumptions                                             *)

let rrt_pq_expose (c:term) (case_th:thm) : tactic =
  W(fun (asl,w) ->
    let ifs = filter (fun (_,th) ->
      is_cond(concl th) && fst(dest_cond(concl th)) = c) asl in
    MAP_EVERY (fun (_,th) ->
      MAP_EVERY ASSUME_TAC (rrt_pq_flatc (REWRITE_RULE [case_th] th))) ifs);;

let rrt_pq_case_expose (c:term) (positive:bool) : tactic =
  W(fun (asl,w) ->
    let th = if positive then EQT_INTRO (rrt_pq_asm_of c asl)
             else rrt_pq_asm_of (mk_neg c) asl in
    rrt_pq_expose c th);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let rrt_pq_choose_tac : tactic =
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `off:num`
    (X_CHOOSE_THEN `hF:num` (X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC))) o
    check (fun th -> is_exists(concl th)));;

let rrt_pq_tac : tactic =
  rrt_pq_setup_tac THEN
  ASM_CASES_TAC rrt_alloc_c THENL
   [rrt_pq_case_expose rrt_alloc_c true THEN
    rrt_pq_outcome_tac S2N_RRT_RDF_ALLOC;
    rrt_pq_case_expose rrt_alloc_c false THEN rrt_pq_choose_tac THEN
    ASM_CASES_TAC rrt_c1 THENL
     [rrt_pq_case_expose rrt_c1 true THEN
      ASM_CASES_TAC rrt_blk THENL
       [rrt_pq_outcome_tac S2N_RRT_RDF_HDR_B;
        rrt_pq_outcome_tac S2N_RRT_RDF_HDR_F];
      rrt_pq_case_expose rrt_c1 false THEN
      ASM_CASES_TAC rrt_c2 THENL
       [rrt_pq_case_expose rrt_c2 true THEN
        rrt_pq_outcome_tac S2N_RRT_RDF_BAD;
        rrt_pq_case_expose rrt_c2 false THEN
        ASM_CASES_TAC rrt_c3 THENL
         [rrt_pq_case_expose rrt_c3 true THEN
          ASM_CASES_TAC rrt_blk THENL
           [rrt_pq_outcome_tac S2N_RRT_RDF_FRAG_B;
            rrt_pq_outcome_tac S2N_RRT_RDF_FRAG_F];
          rrt_pq_case_expose rrt_c3 false THEN
          ASM_CASES_TAC `read X0 s' = word 0` THENL
           [rrt_pq_outcome_tac S2N_RRT_RDOK;
            rrt_pq_outcome_tac S2N_RRT_RDF_CFAIL]]]]];;

let S2N_RRT_POSTQ = prove(S2N_RRT_POSTQ_STMT,rrt_pq_tac);;
