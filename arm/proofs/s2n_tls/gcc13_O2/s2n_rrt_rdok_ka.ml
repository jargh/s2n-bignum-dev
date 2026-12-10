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
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_fail_common.ml";;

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

(* the contexts of the handshake hashes as a list of explicit reads (the     *)
(* numerals of the offsets reduced)                                          *)

let rrt_ok_b2_conv : conv =
  TRY_CONV(REWRITE_CONV[ALL; s2n_handshake_hashes_ctxs_gcc13_O2; MEM]) THENC
  DEPTH_CONV BETA_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC
  TRY_CONV(REWRITE_CONV[COND_CLAUSES]);;

(* a negated equation turned round *)

let rrt_neg_sym (th:thm) : thm =
  let (a,b) = dest_eq (rand (concl th)) in
  NOT_INTRO (DISCH (mk_eq(b,a))
    (MP (NOT_ELIM th) (SYM (ASSUME (mk_eq(b,a))))));;

(* the digest contexts of the handshake hashes are none of the four contexts *)
(* of the keyed MAC state of the callee: the state is the one of the initial *)
(* parameters (x1: the parse block of the null cipher is the initial one),   *)
(* whose four contexts the invariant keeps apart from them (B2 of            *)
(* s2n_int_hashes), and the contexts of a keyed state are the pointers that  *)
(* it stores                                                                 *)

let rrt_ok_x3_tm : term =
  rrt_parse
   ("c = word (pc + 1017784) \
      ==> " ^ String.concat " /\\ "
        (map (fun off -> "~(" ^ rrt_ok_ctx off ^ " = ictx) /\\ ~(" ^
                         rrt_ok_ctx off ^ " = ikctx) /\\ ~(" ^
                         rrt_ok_ctx off ^ " = octx) /\\ ~(" ^
                         rrt_ok_ctx off ^ " = okctx)")
             [472; 32; 88; 144; 200; 256; 312; 368]));;

let rrt_ok_x3 () : thm =
  let case_th = ASSUME `c = word (pc + 1017784):int64` in
  let x1 = MP (rrt_rf_th "x1") case_th in
  let macp = rrt_pq_prove [("x1",x1); ("m",rrt_rf_th "mac_eq")]
    (rrt_parse "word_add (read (memory :> bytes64 (word_add conn \
                (word 168))) s) (word 40) = mac") (ASM_REWRITE_TAC[]) in
  let keyed_t2 = MP (rrt_rf_get rrt_he_keyed) case_th in
  let norm th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE [S2N_RRT_WORD_NEST] th) in
  let t2f = rrt_pq_flatc (norm (REWRITE_RULE [SYM macp;
    s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2] keyed_t2)) in
  let ks = rrt_ok_k_entry () in
  let hl = rrt_pq_flatc (REWRITE_RULE [s2n_int_hashes; LET_DEF; LET_END_DEF;
             S2N_RRT_WORD_NEST] (rrt_rf_pick "s2n_int_hashes" ks)) in
  let inv = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (last hl) in
  let by_rhs (nm:string) (l:thm list) =
    find (fun th -> is_eq(concl th) &&
      (try fst(dest_var(rhs(concl th))) = nm with Failure _ -> false)) l in
  rrt_pq_prove ([("x1",x1); ("mac",macp)] @ map (fun th -> ("t",th)) t2f)
    rrt_ok_x3_tm
    (DISCH_TAC THEN
     (X_CHOOSE_THEN `i0:int64` (X_CHOOSE_THEN `ik0:int64`
       (X_CHOOSE_THEN `o0:int64` (X_CHOOSE_THEN `ok0:int64`
         (X_CHOOSE_THEN `mk0:byte list` (fun kb ->
            let kf = rrt_pq_flatc (norm (REWRITE_RULE
              [s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2]
              (CONJUNCT1 kb))) in
            let b2 = CONV_RULE rrt_ok_b2_conv (CONJUNCT2 kb) in
            let eq a b = TRANS (SYM (by_rhs a t2f)) (by_rhs b kf) in
            let eqs = [eq "ictx" "i0"; eq "ikctx" "ik0"; eq "octx" "o0";
                       eq "okctx" "ok0"] in
            let b2f = rrt_pq_flatc (REWRITE_RULE [DE_MORGAN_THM] b2) in
            REWRITE_TAC eqs THEN
            REWRITE_TAC (map EQF_INTRO (b2f @ map rrt_neg_sym b2f)))))))
       inv));;

let rrt_ok_get_x3 () : thm =
  try rrt_rf_th "x3" with Failure _ ->
    let th = rrt_ok_x3 () in rrt_rf_put "x3" th; th;;

(* the plain record: the decoders of the digest group are unchanged, the    *)
(* digest contexts other than ictx and octx keep their relations (the       *)
(* contexts of the handshake hashes are others: the facts X3)               *)

let rrt_ok_kam_plain (g1:term) (hp:term) (case:thm) : thm =
  let (all_th,mo_th) = rrt_ok_frame_plain case in
  let tie0 = el 0 (rrt_ok_ties_list ()) in
  let eqs = rrt_pq_flatc (MP (SPECL [`am':num`; `am:num`] tie0) mo_th) in
  let x3fs = rrt_pq_flatc (MP (rrt_ok_get_x3 ()) case) in
  let mdr_fn p =
    rrt_pq_prove
      ([("f",all_th)] @ map (fun th -> ("n",th)) x3fs)
      p
      (REWRITE_TAC (rrt_ok_am_rw ()) THEN REPEAT STRIP_TAC THEN
       ASM_MESON_TAC[MEM]) in
  rrt_ok_kapply S2N_RRT_KAM20 g1 hp (rrt_ok_dec_jfn eqs mdr_fn);;

(* ----------------------------------------------------------------------- *)
(* The digest contexts of the handshake hashes at the state after the call   *)
(* (D1b-xiv: s2n_int_hashes has, in its last conjunct, that the four         *)
(* contexts of the keyed MAC state are none of the eight): the pointers that *)
(* the object of the hashes stores are those of before, since its block is a *)
(* live block that the call keeps (it writes the connection, the block of    *)
(* buffer_in and AWS-LC's region).                                          *)
(* ----------------------------------------------------------------------- *)

(* the block of buffer_in is not a block of sz bytes (496 for the hashes)   *)

let rrt_ok_ball_ne_sz (sz:string) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let blobs = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_int_blobs" th)
                       !rrt_rf_asl) in
  let bl = rrt_pq_flatc (REWRITE_RULE [s2n_int_blobs; ALL; LET_DEF;
                                       LET_END_DEF] blobs) in
  let big = find (fun th -> can (find_term (fun t -> t = `16384`)) (concl th))
              bl in
  let big' = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
               (REWRITE_RULE [S2N_RRT_WORD_NEST] big) in
  rrt_pq_prove
    [("big",big');
     ("a",n "~(bdata = word 0) ==> MEM (bdata,val ball) (live2 h) /\\ \
             val bsize <= val ball /\\ val bdata + val bsize < 2 EXP 64 /\\ \
             5 <= val bsize /\\ val len <= val bsize");
     ("b",n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
             ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ val len <= 16384");
     ("c",eqv "bdata"); ("d",eqv "bsize")]
    (rrt_parse (Printf.sprintf "~(%s = val ball)" sz))
    (ASM_CASES_TAC `bdata:int64 = word 0` THENL
      [SUBGOAL_THEN `ball:int32 = word 0` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
       ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
       SUBGOAL_THEN `~(read (memory :> bytes64 (word_add (conn:int64)
          (word 1672))) (s:armstate) = word 0)` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
       SUBGOAL_THEN `16384 <= val (bsize:int32)` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
       SUBGOAL_THEN `val (bsize:int32) <= val (ball:int32)` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
       ASM_ARITH_TAC]);;

(* the pointers of the digest contexts that the object of the handshake     *)
(* hashes stores are those of before (the block is a live block that the    *)
(* call keeps): the equations for the eight offsets, and the one for the    *)
(* pointer to the object itself                                              *)

let rrt_ok_hs_offs = [472; 32; 88; 144; 200; 256; 312; 368];;

let rrt_ok_hs_blk () : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let ks = rrt_ok_k_entry () in
  let hs = `read (memory :> bytes64 (word_add (conn:int64) (word 1912)))
              (s:armstate)` in
  let hl = rrt_pq_flatc (REWRITE_RULE [s2n_int_hashes; LET_DEF; LET_END_DEF;
             S2N_RRT_WORD_NEST] (rrt_rf_pick "s2n_int_hashes" ks)) in
  let hs_nz = find (fun th -> aconv (concl th)
                (mk_neg(mk_eq(hs,`word 0:int64`)))) hl in
  let sh = rrt_pq_flatc (REWRITE_RULE [s2n_srv_heap; LET_DEF; LET_END_DEF]
             (rrt_rf_pick "s2n_srv_heap" ks)) in
  let mem_t (lv:term) =
    mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                    mk_pair(hs,`496`)),lv) in
  let imp = find (fun th -> is_imp(concl th) &&
    aconv (rand(concl th)) (mem_t `(live:H->(int64#num)list) h`)) sh in
  let mem_live = MP imp hs_nz in
  let uniq = rrt_rf_th "uniq" in
  let ne_by (other:term) (sz:term) (mem_o:thm) =
    rrt_pq_prove [("u",uniq); ("m",mem_live); ("c",mem_o)]
      (mk_neg(mk_eq(hs,other)))
      (DISCH_TAC THEN
       SUBGOAL_THEN (mk_eq(`496`,sz)) MP_TAC THENL
        [FIRST_X_ASSUM(fun th -> if is_forall(concl th)
           then MATCH_MP_TAC th else NO_TAC) THEN
         MAP_EVERY EXISTS_TAC [hs; other] THEN ASM_REWRITE_TAC[];
         ARITH_TAC]) in
  let ne_conn = ne_by `conn:int64` `4280` (rrt_rf_th "mem_conn") in
  let ne_cfg = ne_by `cfgp:int64` `552` (rrt_rf_th "mem_cfgp") in
  let ne_p = ne_by `p:int64` `952` (rrt_rf_th "mem_p") in
  let live2_t = `s2n_hsee_carves_live (live:H->(int64#num)list)
     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H)` in
  let mem_live2 = rrt_pq_prove
    [("m",mem_live); ("a",ne_conn); ("b",ne_cfg); ("c",ne_p)]
    (mem_t live2_t)
    (REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; MEM; FST] THEN
     ASM_REWRITE_TAC[]) in
  let ball_ne = rrt_ok_ball_ne_sz "496" in
  let ne_bd = rrt_pq_prove [("n",ball_ne); ("e",eqv "ball")]
    (mk_neg(mk_eq(mk_pair(hs,`496`),
       `(read (memory :> bytes64 (word_add conn (word 1672))) s,
         val (read (memory :> bytes32 (word_add conn (word 1684))) s))`)))
    (REWRITE_TAC[PAIR_EQ; GSYM (eqv "ball")] THEN ASM_REWRITE_TAC[]) in
  let lk_inst = SPECL [live2_t;
      `(read (memory :> bytes64 (word_add conn (word 1672))) s,
        val (read (memory :> bytes32 (word_add conn (word 1684))) s))`;
      hs; `496`; `s:armstate`; `s':armstate`] S2N_RRT_LIVE_KEPT in
  let blk = MP lk_inst (CONJ (rrt_rf_th "livekept") (CONJ mem_live2 ne_bd)) in
  blk;;

(* the equations for the eight pointers and for the pointer to the object *)

let rrt_ok_hs_ptrs () : thm list =
  let blk = rrt_ok_hs_blk () in
  let feq = rrt_fc_feq_prem () in
  let hs = `read (memory :> bytes64 (word_add (conn:int64) (word 1912)))
              (s:armstate)` in
  let tm = list_mk_conj (map (fun off ->
    mk_eq(subst [mk_comb(`word:num->int64`,mk_small_numeral off),
                      `ofs:int64`; hs,`b:int64`]
      `read (memory :> bytes64 (word_add (b:int64) (ofs:int64)))
         (s':armstate)`,
      `word 0:int64`)) rrt_ok_hs_offs) in
  feq 1912 64 :: rrt_kept_eqs hs 496 blk tm;;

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
  let ptrs = rrt_ok_hs_ptrs () in
  let x3fs = rrt_pq_flatc (MP (rrt_ok_get_x3 ()) case) in
  rrt_pq_prove
    ([("a",a32); ("h",hdef); ("m",macp);
      ("a33",n "read (memory :> bytes(ka,kl)) s' = am'")]
     @ map (fun th -> ("k",th)) k168
     @ map (fun th -> ("p",th)) ptrs
     @ map (fun th -> ("x",th)) x3fs)
    mac_at
    (REWRITE_TAC[LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REWRITE_TAC k168 THEN ASM_REWRITE_TAC[] THEN
     MAP_EVERY EXISTS_TAC [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                           `okctx:int64`; `mkey:byte list`] THEN
     ASM_REWRITE_TAC[] THEN
     CONV_TAC rrt_ok_b2_conv THEN
     REWRITE_TAC ptrs THEN
     REWRITE_TAC (map EQF_INTRO (x3fs @ map rrt_neg_sym x3fs)));;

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
