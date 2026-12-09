(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ         *)
(* DRIVER:                                                                   *)
(* the proof of S2N_RRS_POSTQ (s2n_rrs_call_stmts_spec.ml): the              *)
(* postcondition of the callee at the state after the call gives the         *)
(* postcondition of the statement of the call.                               *)
(* The postcondition of the callee has three cases, and the proof is by      *)
(* them:                                                                     *)
(*  - the header is complete (the pending bytes and the m bytes of the       *)
(*    input that were read make five or more): the driver escapes, by the    *)
(*    exit class X0 (the first byte is 128 or more) or X11 (the length is    *)
(*    above 16384) of the abstract machine, after the m bytes                *)
(*    (S2N_RRS_ESCAPE, S2N_RRS_X0, S2N_RRS_X11); the pending bytes are       *)
(*    those of the head invariant (S2N_RRS_PEND);                            *)
(*  - the allocation of the input buffer failed, or fewer than five bytes    *)
(*    could be had: the outcome is the failed or the blocked outcome of      *)
(*    s2n_rio_rdf, which the two statements of s2n_rrs_rdf_spec.ml           *)
(*    (assumed there) give from the facts of the branch of the               *)
(*    postcondition; the rest of the postcondition of the call (the          *)
(*    registers, the stack words, the loaded code, the data segment) is      *)
(*    what the frame of the callee keeps (S2N_RRS_AFTER).                    *)
(* The tactics select the facts by their exact terms.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_n5_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;

(* ------------------------------------------------------------------------- *)
(* The facts that the frame of the callee keeps (S2N_RRS_AFTER) and the      *)
(* closing of the disjunct "after" of the postcondition.                     *)
(* ------------------------------------------------------------------------- *)

let rrs_pq_after_th asl =
  let get t = rrs_pq_asm_of t asl in
  let hy = rrs_pq_asm_of s2n_rio_hyps asl in
  let envf = rrs_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
  let cbw_le =
    (fun l -> CONJ (find (fun th -> concl th = `256 <= cbw`) l)
                      (find (fun th -> concl th = `cbw <= 120000`) l))
      (rrs_pq_flatc hy) in
  let side = map get (conjuncts rrs_side_tm) in
  let ok = el 0 side and exconn = el 1 side and exp = el 2 side
  and seqp_c = el 3 side and mac_c = el 4 side in
  let bl = rand(concl ok) in
  let eqv n = rrs_pq_asm_eq_of (rrs_t2v n) asl in
  let n1 = get (rrs_parse "~(isv = word 1)") in
  let frame = get rrs_t2frame_ss in
  let fr' = REWRITE_RULE [n1; eqv "regions2"; eqv "sp2"; eqv "skh";
                          eqv "ssl2"] frame in
  let inst = MP (SPECL [`pc:num`; `sk:num`; `cbw:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; bl; `conn:int64`; rrs_t2v "p";
        rrs_t2v "seqp"; rrs_t2v "mac"] S2N_RRS_AFTER)
    (end_itlist CONJ [el 0 envf; el 1 envf; el 2 envf; cbw_le; exconn; exp;
                      seqp_c; mac_c; ok]) in
  let inst' = REWRITE_RULE [MAP] inst in
  rrs_pq_flatc (MP (SPECL [`s:armstate`; `s':armstate`] inst') fr');;

let rrs_pq_close_after asl (b:term) (ex_th:thm) : thm =
  let after = rrs_pq_after_th asl in
  let known = filter (fun th -> is_eq(concl th)) (map snd asl @ after) in
  let loaded' =
    MP (hd after)
       (snd(find (fun (_,th) ->
                   rrs_pq_has_const "aligned_bytes_loaded" (concl th) &&
                   not (is_imp(concl th))) asl)) in
  end_itlist CONJ (map (fun c ->
    if is_exists c then ex_th
    else if rrs_pq_has_const "aligned_bytes_loaded" c then loaded'
    else (let (l,r) = dest_eq c in rrs_pq_chain known l r 4)) (conjuncts b));;

(* ------------------------------------------------------------------------- *)
(* The setup: the hypotheses, the facts of the head, the environment, the    *)
(* status of the record 0 and the postcondition without its first case.      *)
(* ------------------------------------------------------------------------- *)

let rrs_pq_setup_tac : tactic =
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
   let head = find (fun t -> rrs_pq_has_const "s2n_drv_head" (concl t))
                   (rrs_pq_flatc mid) in
   let ties = rrs_pq_flatc (MATCH_MP S2N_RRS_HEAD_TIES head) in
   let envf = rrs_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
   let isv0 =
     MP (MP (SPECL (s2n_rio_vars @ [`s:armstate`]) S2N_RRS_ISV0) hy) mid in
   let isv_is0 = TRANS (rrs_pq_def_of defs "isv") isv0 in
   let n1 = rrs_pq_prove [("a",isv_is0)] `~(isv = word 1:int32)`
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV) in
   let post1 = REWRITE_RULE [n1] post in
   MAP_EVERY ASSUME_TAC ([hy; mid] @ rrs_pq_flatc mid @ rrs_pq_flatc defs @
                         rrs_pq_flatc t2h @ rrs_pq_flatc side @ ties @ envf @
                         [isv0; n1; post1; frame]));;

(* the postcondition of the callee: the assumption that has the model of the *)
(* allocator of the callee (its first conjunct and the others)               *)

let rrs_pq_post1 asl =
  snd(find (fun (_,th) ->
    rrs_pq_has_var "heap_repr2" (concl th) && is_conj(concl th) &&
    not (is_eq(concl th))) asl);;

(* ------------------------------------------------------------------------- *)
(* The case of the allocation failure and the case of fewer than five bytes: *)
(* the outcome rdf of the two statements of s2n_rrs_rdf_spec.ml.             *)
(* ------------------------------------------------------------------------- *)

let rrs_pq_alloc_cond = rrs_parse "bdata = word 0 /\\ pb = word 0";;
let rrs_pq_c5 = rrs_parse "val hwc + val bwc - val brc + m < 5";;

let rrs_pq_rdf_tac (stmt:thm) (prep:(string*thm) list -> thm list) : tactic =
  W(fun (asl,w) ->
    MAP_EVERY ASSUME_TAC (prep asl) THEN
    W(fun (asl,w) ->
      let inst = SPEC_ALL stmt in
      let rdf_th =
        MP inst (rrs_pq_prove_conj asl (fst(dest_imp(concl inst)))) in
      let (_,b) = dest_disj w in
      let ex_goal = last (conjuncts b) in
      let x0 = rrs_pq_asm_of (rrs_parse "read X0 s' = word 4294967295") asl in
      let ex_th = TAC_PROOF((asl,ex_goal),
        X_CHOOSE_THEN `g':tls_ghost`
          (X_CHOOSE_THEN `h':H` ASSUME_TAC) rdf_th THEN
        EXISTS_TAC `g':tls_ghost` THEN EXISTS_TAC `h':H` THEN
        CONJ_TAC THENL [ACCEPT_TAC x0; FIRST_ASSUM ACCEPT_TAC]) in
      DISJ2_TAC THEN ACCEPT_TAC (rrs_pq_close_after asl b ex_th)));;

let rrs_pq_alloc_tac =
  rrs_pq_rdf_tac S2N_RRS_RDF_ALLOC (fun asl ->
    let case_th = rrs_pq_asm_of rrs_pq_alloc_cond asl in
    rrs_pq_flatc (REWRITE_RULE [EQT_INTRO case_th] (rrs_pq_post1 asl)));;

let rrs_pq_n5_tac =
  rrs_pq_rdf_tac S2N_RRS_RDF_N5 (fun asl ->
    let c5_th = rrs_pq_asm_of rrs_pq_c5 asl in
    let n0 = snd(find (fun (_,th) -> is_cond(concl th) &&
                       fst(dest_cond(concl th)) = rrs_pq_c5) asl) in
    rrs_pq_flatc (REWRITE_RULE [EQT_INTRO c5_th] n0));;

(* ------------------------------------------------------------------------- *)
(* The escape: at least five bytes (the pending and the m read).             *)
(* ------------------------------------------------------------------------- *)

let rrs_pq_escape_tac : tactic = W(fun (asl,w) ->
  let get t = rrs_pq_asm_of (rrs_parse t) asl in
  let tie_inp = get "inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g" in
  let tie_out = get "outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g" in
  let inp_eq = get "inp = inpf" and outp_eq = get "outp = outpf" in
  let st_eq = get "st = read (memory :> bytes(io,iol)) s" in
  let f1 = get "m <= LENGTH (inp st)" in
  let f2 = get ("inp (read (memory :> bytes (io,iol)) s') = " ^
                "SUB_LIST (m,LENGTH (inp st) - m) (inp st)") in
  let f3 = get "outp (read (memory :> bytes (io,iol)) s') = outp st" in
  let rw = REWRITE_RULE [inp_eq; outp_eq; st_eq; tie_inp; tie_out] in
  let f1' = rw f1 and f2' = rw f2 and f3' = rw f3 in
  let eqv n = rrs_pq_asm_eq_of (rrs_t2v n) asl in
  let rest_eq = get "s2n_srv_pending_in conn s = tls_g_rest g" in
  let case_len = get "LENGTH (tls_g_rest g) < 5" in
  let pend_th = MP (SPECL [`conn:int64`; `tls_g_rest g`; `s:armstate`;
                           rrs_t2v "hwc"; rrs_t2v "bdata"; rrs_t2v "brc";
                           rrs_t2v "bwc"; rrs_t2v "hb"; rrs_t2v "ub"]
                          S2N_RRS_PEND)
      (end_itlist CONJ [rest_eq; case_len; eqv "hwc"; eqv "bdata"; eqv "brc";
                        eqv "bwc"; eqv "hb"; eqv "ub"]) in
  let len_rest = CONJUNCT2(CONJUNCT2 pend_th) in
  let ncase = get "~(val hwc + val bwc - val brc + m < 5)" in
  let ge5 = rrs_pq_prove [("a",len_rest);("b",ncase)]
    (rrs_parse "5 <= LENGTH (tls_g_rest g) + m") (ASM_ARITH_TAC) in
  let rest_nil = rrs_pq_prove [("a",len_rest);("b",ncase)]
    (rrs_parse "tls_g_rest g = [] ==> 1 <= m")
    (DISCH_TAC THEN
     UNDISCH_TAC (rrs_parse "~(val hwc + val bwc - val brc + m < 5)") THEN
     UNDISCH_TAC (rrs_parse
        "LENGTH (tls_g_rest g) = val hwc + val bwc - val brc") THEN
     ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC) in
  let reads = get "tls_srv_reads P cfg g"
  and inv_abs = get "tls_inv_abs P cfg g"
  and swire = get "tls_g_S g = tls_g_wire P g"
  and fl_nil = get "tls_g_fl g = []" in
  let cond_or = get "s2n_rio_cond_ssl2 g \\/ s2n_rio_cond_x11 g" in
  let x0 = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:num`]
                     S2N_RRS_X0)
    (end_itlist CONJ [reads; inv_abs; swire; ASSUME `s2n_rio_cond_ssl2 g`; f1';
                      rest_nil]) in
  let x11 = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:num`]
                      S2N_RRS_X11)
    (end_itlist CONJ [reads; inv_abs; swire; ASSUME `s2n_rio_cond_x11 g`; f1';
                      ge5]) in
  let exit_th = DISJ_CASES cond_or x0 x11 in
  let esc = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`;
                       `fair_w:bool`; `io:int64`; `iol:num`;
                       `inpf:num->byte list`; `outpf:num->byte list`;
                       `g:tls_ghost`; `m:num`; `s':armstate`] S2N_RRS_ESCAPE)
             (end_itlist CONJ [fl_nil; f1'; exit_th; f2'; f3']) in
  DISJ1_TAC THEN ACCEPT_TAC esc);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let rrs_pq_neg_tac : tactic =
  W(fun (asl,w) ->
    let neg_th = rrs_pq_asm_of (mk_neg rrs_pq_alloc_cond) asl in
    MAP_EVERY ASSUME_TAC
      (rrs_pq_flatc (REWRITE_RULE [neg_th] (rrs_pq_post1 asl)))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num`
                  (X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC) o
                check (fun th -> is_exists(concl th))) THEN
  ASM_CASES_TAC rrs_pq_c5 THENL [rrs_pq_n5_tac; rrs_pq_escape_tac];;

let S2N_RRS_POSTQ = prove(S2N_RRS_POSTQ_STMT,
  rrs_pq_setup_tac THEN
  ASM_CASES_TAC rrs_pq_alloc_cond THENL [rrs_pq_alloc_tac; rrs_pq_neg_tac]);;
