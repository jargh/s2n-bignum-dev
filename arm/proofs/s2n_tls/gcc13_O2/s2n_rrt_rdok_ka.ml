(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the instances of the         *)
(* blindness lemmas for the parts Ka and Kr of the invariant at the state    *)
(* after a call that opens a record, for the plain record (the null cipher)  *)
(* and the protected one (the AEAD cipher) of S2N_RRT_RDOK:                  *)
(*  - the antecedent of S2N_RIO_KBLIND_AM: the decoders of the new contents  *)
(*    of AWS-LC's region are those of the old ones (for the plain record the *)
(*    digest group is unchanged by s2n_hmac_frame and the AEAD group, the    *)
(*    key objects and the certificate keys follow from the ties of the       *)
(*    environment; the digest contexts of the handshake hashes are others    *)
(*    than the two of the record MAC, by S2N_RRT_OK_EXTRA; for the           *)
(*    protected record the AEAD group is unchanged by aead_frame and the     *)
(*    object of the context is as before), and the MAC state of the record   *)
(*    MAC of the initial parameters (the callee's own for the plain record,  *)
(*    kept for the protected one: the initial block is not the parse block); *)
(*  - the antecedent of S2N_RIO_KBLIND_R: the client's sequence number of    *)
(*    the secure block (unchanged for the plain record, one more for the     *)
(*    protected one).                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_explicit.ml";;

(* the equations that turn the contents of the region at s and s' into the *)
(* ghosts am and am'                                                       *)

let rrt_ok_am_rw () : thm list =
  [rrt_rf_gets "read (memory :> bytes(ka,kl)) s' = am'";
   SYM (rrt_rf_def "am")];;

(* the decoder facts of the plain record (the null cipher): the digest     *)
(* group is unchanged and the digest contexts other than the two of the    *)
(* record MAC keep their relations                                         *)

let rrt_ok_frame_plain (case:thm) : thm * thm =
  let opf = rrt_ok_open_facts true case in
  let fr = REWRITE_RULE [s2n_hmac_frame] (el 3 opf) in
  let (all_th,ko_th) = CONJ_PAIR fr in
  let ko_def = snd(find (fun (_,th) -> is_eq(concl th) &&
                  (try fst(dest_var(lhs(concl th))) = "ko"
                   with Failure _ -> false)) !rrt_rf_asl) in
  let mo_th = REWRITE_RULE [ko_def; EQT_INTRO case; COND_CLAUSES;
                            injectivity "sum"] ko_th in
  (all_th,mo_th);;

(* the five decoder equalities of the antecedent from equalities eqs, and  *)
(* the eight digest relations from mdr_fn                                  *)

let rrt_ok_dec_jfn (eqs:thm list) (mdr_fn:term -> thm) : term -> thm =
  fun p ->
    if is_eq p then begin
      let nm = fst(dest_var(rator(lhand p))) in
      let e = find (fun th ->
        let l = lhand(concl th) in
        is_comb l && (try fst(dest_var(rator l)) = nm with Failure _ -> false))
        eqs in
      rrt_pq_prove (("e",e) :: map (fun th -> ("r",th)) (rrt_ok_am_rw ())) p
        (REWRITE_TAC (rrt_ok_am_rw ()) THEN ASM_REWRITE_TAC[])
    end
    else if is_forall p then mdr_fn p
    else failwith "rrt_ok_dec_jfn";;

let rrt_ok_ties_list () : thm list =
  rrt_pq_flatc (REWRITE_RULE [s2n_lib_ties] (rrt_ok_ties ()));;

(* the plain record: the decoders of the digest group are unchanged, the    *)
(* digest contexts other than ictx and octx keep their relations (the       *)
(* contexts of the handshake hashes are others: the facts X3)               *)

let rrt_ok_kam_plain (g1:term) (hp:term) (case:thm) : thm =
  let (all_th,mo_th) = rrt_ok_frame_plain case in
  let tie0 = el 0 (rrt_ok_ties_list ()) in
  let eqs = rrt_pq_flatc (MP (SPECL [`am':num`; `am:num`] tie0) mo_th) in
  let x3fs = rrt_pq_flatc (MP (rrt_rf_th "x3") case) in
  let mdr_fn p =
    rrt_pq_prove
      ([("f",all_th)] @ map (fun th -> ("n",th)) x3fs)
      p
      (REWRITE_TAC (rrt_ok_am_rw ()) THEN REPEAT STRIP_TAC THEN
       ASM_MESON_TAC[MEM]) in
  rrt_ok_kapply S2N_RRT_KAM20 g1 hp (rrt_ok_dec_jfn eqs mdr_fn);;

(* the keyed MAC state of the initial parameters at the state after the     *)
(* call: the callee's own fact for the plain record (the parse block is the *)
(* initial one: X1, and the MAC state is at p + 40)                        *)

let rrt_ok_macat_plain (kam:thm) (case:thm) : thm =
  let n x = rrt_rf_gets x in
  let parts = conjuncts (concl kam) in
  let hashes_imp = last parts in
  let mac_at = lhand hashes_imp in
  let a32 = MP (n "c = word (pc + 1017784) ==> \
      s2n_hmac_keyed_gcc13_O2 pc mds mdr H am' mac ictx ikctx octx okctx 0 \
      mkey s'") case in
  let pdef = find (fun th -> is_eq(concl th) && lhs(concl th) = `P:tls_prims`)
               (rrt_pq_flatc (rrt_rf_th "hy")) in
  let hdef = rrt_pq_prove [("a",pdef)] (rrt_parse "tls_p_H P = H")
    (ASM_REWRITE_TAC[s2n_prims_of; tls_p_H]) in
  let x1 = MP (rrt_rf_th "x1") case in
  let mac_eq = rrt_rf_th "mac_eq" in
  let macp = rrt_pq_prove [("x1",x1); ("m",mac_eq)]
    (rrt_parse "word_add (read (memory :> bytes64 (word_add conn (word 168))) \
                s) (word 40) = mac")
    (ASM_REWRITE_TAC[]) in
  let kept = rrt_rf_th "kept" in
  let conn576 = rrt_pq_prove [("k",kept)]
    (rrt_parse "read (memory :> bytes(conn,576)) s' = \
                read (memory :> bytes(conn,576)) s")
    (UNDISCH_TAC (concl kept) THEN REWRITE_TAC[ALL] THEN
     CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let k168 = rrt_kept_eqs `conn:int64` 576 conn576
    (rrt_parse "read (memory :> bytes64 (word_add conn (word 168))) s'") in
  rrt_pq_prove
    ([("a",a32); ("h",hdef); ("m",macp);
      ("a33",n "read (memory :> bytes(ka,kl)) s' = am'")]
     @ map (fun th -> ("k",th)) k168)
    mac_at
    (REWRITE_TAC[LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REWRITE_TAC k168 THEN ASM_REWRITE_TAC[] THEN
     MAP_EVERY EXISTS_TAC [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                           `okctx:int64`; `mkey:byte list`] THEN
     ASM_REWRITE_TAC[]);;

(* ======================================================================= *)
(* The instance of the lemma for the sequence numbers of the record layer   *)
(* (Kr). The client's sequence number of the secure block, at the state     *)
(* after the call: unchanged for the plain record (the secure block is not  *)
(* the parse block: it is another live block, kept), one more for the       *)
(* protected record (the parse block is the secure block).                  *)
(* ======================================================================= *)

let rrt_ok_secfacts () : thm * thm * thm =
  let ks = rrt_ok_k_entry () in
  let fs = rrt_pq_flatc (REWRITE_RULE [s2n_int_aead; LET_DEF; LET_END_DEF]
             (rrt_rf_pick "s2n_int_aead" ks)) in
  (el 0 fs, el 1 fs, el 2 fs);;

let rrt_ok_relrec () : thm * thm =
  let ks = rrt_ok_k_entry () in
  let rr = rrt_pq_flatc (REWRITE_RULE [s2n_rel_rec; LET_DEF; LET_END_DEF]
             (rrt_rf_pick "s2n_rel_rec" ks)) in
  let nf k = mk_eq(`tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost)))`,
                   mk_small_numeral k) in
  (find (fun th -> is_imp(concl th) && lhand(concl th) = nf 1) rr,
   find (fun th -> is_imp(concl th) && lhand(concl th) = nf 2) rr);;

let rrt_ok_kr_plain (g1:term) (hp:term) (case:thm) : thm =
  let (sec_nz,_,ne) = rrt_ok_secfacts () in
  let (rr1,rr2) = rrt_ok_relrec () in
  let x1 = MP (rrt_rf_th "x1") case in
  let sec = `read (memory :> bytes64 (word_add conn (word 176)))
               (s:armstate)` in
  let qp = rrt_pq_prove [("ne",ne); ("x1",x1)] (mk_neg(mk_eq(sec,`p:int64`)))
             (ASM_REWRITE_TAC[]) in
  let kept = rrt_ok_block_kept sec sec_nz qp in
  let fk = MP (SPECL [sec; `952`; `936`; `8`; `s:armstate`; `s':armstate`]
                 S2N_RRT_FIELD_KEPT)
    (CONJ (EQT_ELIM(NUM_REDUCE_CONV `936 + 8 <= 952`))
      (CONJ (EQT_ELIM(NUM_REDUCE_CONV `952 < 2 EXP 64`)) kept)) in
  let fl = MP (SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,sec),
                              `word 936:int64`); `8`; `s:armstate`;
                      `s':armstate`] S2N_RRT_BYTELIST_KEPT) fk in
  let g1f = map snd (filter (fun (nm,_) -> nm = "g1") !rrt_rf_f) in
  let cseq (rr:thm) (nf:term) : thm =
    let a = ASSUME nf in
    let cs = find (fun th -> can (find_term (fun t -> t = `936`)) (concl th))
               (rrt_pq_flatc (MP rr a)) in
    DISCH nf (TRANS fl cs) in
  let nfin k = mk_eq(`tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost)))`,
                     mk_small_numeral k) in
  let th1 = cseq rr1 (nfin 1) and th2 = cseq rr2 (nfin 2) in
  let jfn p =
    if not (is_imp p && can (find_term (fun t -> t = `tls_nfin`)) p)
    then failwith "rrt_ok_kr_plain: jfn" else
    rrt_pq_prove ([("a",th1); ("b",th2)] @ map (fun th -> ("g",th)) g1f) p
      (REWRITE_TAC (S2N_RRT_FILTER_APPEND :: g1f) THEN
       REWRITE_TAC[COND_CLAUSES; ADD_0] THEN ASM_REWRITE_TAC[]) in
  rrt_ok_kapply S2N_RRT_KR20 g1 hp jfn;;
