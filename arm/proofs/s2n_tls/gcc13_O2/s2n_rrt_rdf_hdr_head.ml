(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: what the proofs of the two   *)
(* outcomes with fewer than five bytes of the record header                  *)
(* (S2N_RRT_RDF_HDR_F and S2N_RRT_RDF_HDR_B of s2n_rrt_outcomes_spec.ml)     *)
(* share. The facts of the case of the block of buffer_in (the callee        *)
(* allocated it or it was there), and the head invariant at the state after  *)
(* the call, by S2N_RRS_HEAD5 of s2n_rrs_head5_proof.ml (the head invariant  *)
(* at the state after a short read, from the invariant at the entry and the  *)
(* facts of the postcondition of the callee: the new values of the cursors,  *)
(* of the blob of buffer_in and of the counter wire_bytes_in, the pieces of  *)
(* the connection that it keeps and the agreement of the bytes outside the   *)
(* written regions: the premises are those of the blindness premise lemma    *)
(* S2N_RRT_BLIND_F for the frame of T2). The head invariant has the facts    *)
(* of the failed outcome too (the configuration, the heap, the buffers).     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_head5_proof.ml";;

(* the facts of the case: bdata = word 0 (the callee allocated the block of  *)
(* buffer_in: the heap is h1) or not (the heap is h)                         *)

let rrt_hf_facts (bz:bool) : term =
  let n x = rrt_rf_gets x in
  let hp = if bz then `h1:H` else `h:H` in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let ph0 = rrt_rf_get rrt_ph0 in
  let ph0' = rrt_pq_flatc
    (REWRITE_RULE [if bz then EQT_INTRO case else EQF_INTRO case] ph0) in
  let hrepr2 = if bz then el 0 ph0' else el 0 ph0' in
  rrt_rf_carved hp hrepr2;
  let mono =
    if bz then
      rrt_pq_prove [("a",REWRITE_RULE [rrt_rf_eqv "live2"] (el 1 ph0'))]
        `!x. MEM x (s2n_hsee_carves_live (live:H->(int64#num)list)
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))
             ==> MEM x (s2n_hsee_carves_live live
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h1:H))`
        (ASM_REWRITE_TAC[MEM] THEN MESON_TAC[])
    else
      rrt_pq_prove []
        `!x. MEM x (s2n_hsee_carves_live (live:H->(int64#num)list)
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))
             ==> MEM x (s2n_hsee_carves_live live
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))`
        (MESON_TAC[]) in
  rrt_rf_put "carved_mono" mono;
  rrt_rf_live_mono hp mono;
  let goal = el 13 rrt_kbf_bfh in
  rrt_rf_put "livekept"
    (let th0 = CONV_RULE (DEPTH_CONV BETA_CONV)
         (REWRITE_RULE [rrt_rf_eqv "cont"; rrt_rf_eqv "live2";
                        rrt_rf_def "bdata"; rrt_rf_eqv "ball"]
            (rrt_rf_get (rrt_parse
               "ALL (\\blk. read (memory :> bytes blk) s' = cont blk) \
                (FILTER (\\b. ~(b = bdata,val ball)) (live2 h))"))) in
     EQ_MP (ALPHA (concl th0) goal) th0);
  rrt_rf_gf `m:num`;
  rrt_rf_kbf `s2n_rio_gf (g:tls_ghost) m` hp;
  hp;;

(* the agreement premise: the conclusion of the blindness premise lemma *)

let rrt_hb_agr () : thm =
  let envf = rrt_pq_flatc (rrt_rf_th "envf") in
  let bfh = [el 0 envf; el 1 envf; el 2 envf;
             rrt_cbw_le_of (rrt_rf_th "hy")] @
            map (fun i -> rrt_rf_get (el i rrt_kbf_bfh)) [4;5;6;7;8;9] @
            [rrt_rf_th "pw";
             EQ_MP (SYM rrt_kbf_frame_eq) (rrt_rf_th "frame");
             rrt_rf_th "kept"; rrt_rf_th "livekept"] in
  MP (SPEC_ALL S2N_RRT_BLIND_F) (end_itlist CONJ bfh);;

(* the bytes of a kept region, also from a 32-bit field *)

let rrt_rf_mk_b32 a st =
  subst [a,`a:int64`; st,`st:armstate`]
    `read (memory :> bytes32 (a:int64)) (st:armstate)`;;

let rrt_hb_piece (r:term) : thm =
  try rrt_rf_piece r with Failure _ ->
    let (a,n) = dest_pair r in
    let eqs = filter (fun th -> is_eq(concl th)) (map snd !rrt_rf_asl) in
    MATCH_MP S2N_RRS_B32_KEEP
      (rrt_pq_chain eqs (rrt_rf_mk_b32 a `s':armstate`)
                        (rrt_rf_mk_b32 a `s:armstate`) 4);;

(* the bytes of the connection outside the pieces that the call writes *)

let rrt_hb_premise () : thm =
  let kp = rand(concl(REWRITE_CONV[WORD_ADD_0]
             (rrs_bh_kept_tm rrs_bh5_flags `conn:int64`))) in
  let ths = map rrt_hb_piece (dest_list kp) in
  let kept5 = rrt_pq_prove (map (fun th -> ("p",th)) ths)
    (mk_comb(mk_comb(rrs_bh_all_c,
       `\r:int64#num. read (memory :> bytes r) (s':armstate) =
                      read (memory :> bytes r) (s:armstate)`),kp))
    (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     ASM_REWRITE_TAC[]) in
  MP (SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
            (rrs_bh_connk_of rrs_bh5_flags)) kept5;;

(* the case of the blob of buffer_in (the disjunction of the lemma) *)

let rrt_hb_case (bz:bool) (hp:term) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let bdef = rrt_rf_def "bdata" in
  let ph0' = rrt_pq_flatc
    (REWRITE_RULE [if bz then EQT_INTRO case else EQF_INTRO case]
                  (rrt_rf_get rrt_ph0)) in
  let rd_defs = REWRITE_RULE [bdef; eqv "bsize"; eqv "ball"; eqv "bg"] in
  let hq_le = REWRITE_RULE
    [eqv "bsize1"; if bz then EQT_INTRO case else EQF_INTRO case;
     rrs_val16384; COND_CLAUSES] (n "hq <= val bsize1") in
  let goal = vsubst [`pb:int64`,`nd:int64`; hp,`h':H`] rrs_h5_caseab in
  if bz then begin
    let c1 = REWRITE_RULE [bdef] case in
    let a94c = rrt_pq_flatc
      (MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
              ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ \
              val len <= 16384") case) in
    let c2 = rd_defs (el 0 a94c) and c3 = rd_defs (el 1 a94c) in
    let c4 = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                        `s:armstate`] S2N_RRS_IND0)
                (end_itlist CONJ [n "s2n_int_bufs conn live h s"; c1; c2]) in
    let c5 = rrt_pq_prove [("a",n "~(bdata = word 0 /\\ pb = word 0)");
                           ("b",case)] `~(pb:int64 = word 0)`
             (ASM_MESON_TAC[]) in
    (* the new block: not wrapping, apart from the live blocks of h *)
    let hr = rrt_rf_th "hrepr" in
    let nb = MP (SPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `h1:H`; `pb:int64`; `conn:int64`; `cfgp:int64`; `p:int64`]
        S2N_RRS_NEWBLOCK)
      (end_itlist CONJ
        [el 3 (rrt_pq_flatc (rrt_rf_th "envf")); hr;
         n "s2n_hsee_carves_ok [conn,4280; cfgp,552; p,952]";
         MATCH_MP S2N_RRS_ZERO_APART
           (el 1 (rrt_pq_flatc (rrt_rf_th "envf")));
         el 4 (rrt_pq_flatc (rrt_rf_th "envf"));
         rrt_rf_th "mem_conn"; rrt_rf_th "mem_cfgp"; rrt_rf_th "mem_p";
         REWRITE_RULE [eqv "regions2"; eqv "heap_repr2"; eqv "live2"]
           (n "allocator_model regions2 align heap_repr2 live2 alloc free");
         n "alloc h 16384 = pb,h1"; c5]) in
    let mem_pb = rrt_pq_prove [("e",REWRITE_RULE [eqv "live2"] (el 1 ph0'))]
      `MEM (pb:int64,16384) ((live:H->(int64#num)list) (h1:H))`
      (SUBGOAL_THEN `MEM (pb:int64,16384) (s2n_hsee_carves_live
          (live:H->(int64#num)list) [conn:int64,4280; cfgp:int64,552;
          p:int64,952] (h1:H))` MP_TAC THENL
        [ASM_REWRITE_TAC[MEM]; REWRITE_TAC[S2N_HSEE_CARVES_LIVE] THEN
         MESON_TAC[]]) in
    let disj1 = end_itlist CONJ
      [c1; c2; c3; c4; c5; el 2 ph0'; el 3 ph0'; el 4 ph0'; el 5 ph0';
       mem_pb; CONJUNCT1 nb; hq_le; CONJUNCT2 nb] in
    rrt_pq_prove [("d",disj1)] goal
      (DISJ1_TAC THEN ASM_REWRITE_TAC[])
  end else begin
    let s'eq = map rd_defs (map (fun i -> el i ph0') [1;2;3;4]) in
    let disj2 = end_itlist CONJ (s'eq @ [rd_defs hq_le]) in
    rrt_pq_prove [("d",disj2)] goal
      (DISJ2_TAC THEN ASM_REWRITE_TAC[])
  end;;

(* D1b-xiv (s2n_srv_in_rel): while the header is incomplete the read cursor  *)
(* of buffer_in is the write cursor of header_in and the stuffer `in` has    *)
(* nothing unread, so that the new cursor w of buffer_in (T2: w = bwc + m)   *)
(* is the new count of the bytes of the header, hwc + ucnt + m              *)

let rrt_hb_weq () : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let head = rrt_rf_get (rrs_h5_head "h" "g" "s") in
  let hpts = rrt_pq_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT))) head) in
  let find_pt name = find (fun th -> rrt_rf_is_app name th) hpts in
  let rev_eqs = map (fun x -> SYM (eqv x)) ["hwc"; "brc"; "bwc"; "iw"; "ir"] in
  let g th = REWRITE_RULE rev_eqs th in
  let inrel = rrt_pq_flatc
    (g (CONV_RULE (rrs_bh_pred_conv [s2n_srv_in_rel])
                  (find_pt "s2n_srv_in_rel"))) in
  let bufs = rrt_pq_flatc
    (g (CONV_RULE (rrs_bh_pred_conv [s2n_int_bufs; s2n_int_stuffer; ALL])
                  (find_pt "s2n_int_bufs"))) in
  let pick tm l = find (fun th -> aconv (concl th) tm) l in
  let i2 = pick (rrt_parse "val hwc < 5 ==> val ir = val iw") inrel in
  let i4 = pick (rrt_parse "val hwc < 5 ==> val brc = val hwc") inrel in
  let le = pick (rrt_parse "val brc <= val bwc") bufs in
  rrt_pq_prove
    [("w",n "w = val bwc + m"); ("c1",rrt_rf_get rrt_c1);
     ("u",eqv "ucnt"); ("i2",i2); ("i4",i4); ("b",le)]
    (rrt_parse "w = val hwc + ucnt + m")
    (SUBGOAL_THEN `val (hwc:int32) < 5` ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `val (ir:int32) = val (iw:int32)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `val (brc:int32) = val (hwc:int32)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
     ASM_ARITH_TAC);;

(* the head invariant at the state after the call *)

let rrt_hb_head (bz:bool) (hp:term) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let m_le = rw (n "m <= LENGTH (inp st)") in
  let c1 = rrt_rf_get rrt_c1 in
  let le5 = rrt_pq_prove
    [("a",n "LENGTH (tls_g_rest g) = val hwc + ucnt"); ("b",c1)]
    (rrt_parse "LENGTH (tls_g_rest g) + m < 5") ASM_ARITH_TAC in
  let hb_ub = n "APPEND hb ub = tls_g_rest g" in
  let pend_post = rrt_pq_prove
    [("a",REWRITE_RULE [eqv "inp"; eqv "st";
       n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g"]
       (n "read (memory :> bytelist (word_add conn (word 1624),\
           val hwc + ucnt + m)) s' = \
           APPEND hb (APPEND ub (SUB_LIST (0,m) (inp st)))"));
     ("b",hb_ub)]
    (rrt_parse "read (memory :> bytelist (word_add conn (word 1624),\
        val hwc + ucnt + m)) s' = \
        APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))")
    (ASM_REWRITE_TAC[APPEND_ASSOC]) in
  let wb = REWRITE_RULE [eqv "wb"]
    (n "read (memory :> bytes64 (word_add conn (word 2096))) s' = \
        word_add wb (word m)") in
  let f1708 = TRANS
    (n "read (memory :> bytes8 (word_add conn (word 1708))) s' = bfl")
    (eqv "bfl") in
  let hwc_le = rrt_pq_prove [("d",eqv "hwc")]
    (rrt_parse "val (read (memory :> bytes32 (word_add conn (word 1660))) s) \
                <= val hwc + ucnt + m")
    (REWRITE_TAC[eqv "hwc"] THEN ARITH_TAC) in
  let inp_tie = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                       SUB_LIST (m,LENGTH (inp st) - m) (inp st)") in
  let out_post =
    rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
  let hp_facts =
    [rrt_rf_th "hy"; rrt_rf_get (rrs_h5_head "h" "g" "s");
     rrt_rf_th "hrepr"; rrt_rf_th "live_mono";
     n "tls_srv_reads P cfg g"; m_le; le5;
     rrt_hb_agr (); rrt_hb_premise (); f1708; rrt_hb_case bz hp;
     hwc_le; pend_post; wb; inp_tie; out_post; rrt_hb_weq ()] in
  let args = s2n_rio_vars @ [hp; `s:armstate`; `s':armstate`; `m:num`;
    `pb:int64`; rrt_parse "val hwc + ucnt + m"; `hh:num`;
    `w:num`; `hq:num`] in
  let inst = SPECL args S2N_RRS_HEAD5 in
  MP inst (rrs_h5_pc (hp_facts @ map snd !rrt_rf_asl @ map snd !rrt_rf_f)
             (fst(dest_imp(concl inst))));;
