(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the failure of the           *)
(* allocation of the input buffer (S2N_RRT_RDF_ALLOC of                      *)
(* s2n_rrt_outcomes_spec.ml).                                                *)
(*                                                                           *)
(* The callee returns -1 with errno S2N_ERR_ALLOC, the heap is the one the   *)
(* allocator leaves after the failed allocation (its live blocks are those   *)
(* before), and it keeps the connection (but the cursors), the input and the *)
(* output of the callbacks' region. The outcome is the failed one of         *)
(* s2n_rio_rdf, with the ghost state of no bytes read (s2n_rio_gf g 0): the  *)
(* error is not of the blocked type, the abstract machine fails (S2N_RRS_    *)
(* STEP_FAILED: fewer than five bytes are pending in shape A of buffer_in),  *)
(* the configuration is the one at the entry, the environment and the checks *)
(* of the configuration hold at the state after the call by the blindness    *)
(* lemma (S2N_RRT_KBF), the connection and the configuration are live       *)
(* blocks of the heap after the call (the carved model of the callee), and   *)
(* the heap part of the invariant holds: the shape and the blobs of the      *)
(* stuffers (s2n_rrt_fail_lemmas.ml: buffer_in is as it was, empty) and the  *)
(* rest by the blindness lemma for the owned blocks (S2N_RRT_KX20).          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_hdr_head.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_fail_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_stages.ml";;

let S2N_RRT_ALLOC_NOT_BLOCKED = prove
 (`~s2n_drv_blocked_type (word 402653185:int32)`,
  REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the facts of the failure of the allocation *)

let rrt_ra_facts () : unit =
  let n x = rrt_rf_gets x in
  rrt_rf_carved `h1:H` (n "heap_repr2 h1 s'");
  rrt_rf_put "carved_mono"
    (rrt_pq_prove [("a",REWRITE_RULE [rrt_rf_eqv "live2"]
                          (n "live2 h1 = live2 h"))]
      `!x. MEM x (s2n_hsee_carves_live (live:H->(int64#num)list)
                   [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))
           ==> MEM x (s2n_hsee_carves_live live
                   [conn:int64,4280; cfgp:int64,552; p:int64,952] (h1:H))`
      (ASM_REWRITE_TAC[]));
  rrt_rf_live_mono `h1:H` (rrt_rf_th "carved_mono");
  let goal = el 13 rrt_kbf_bfh in
  rrt_rf_put "livekept"
    (let a34 = n "ALL (\\blk. read (memory :> bytes blk) s' = cont blk) \
                  (live2 h)" in
     let th0 = CONV_RULE (DEPTH_CONV BETA_CONV)
                 (REWRITE_RULE [rrt_rf_eqv "cont"; rrt_rf_eqv "live2"] a34) in
     let qq = rand(rator(rand goal)) in
     let th1 = SPEC qq (MATCH_MP S2N_RRS_ALL_FILTER th0) in
     EQ_MP (ALPHA (concl th1) goal) th1);
  rrt_rf_gf `0`;
  rrt_rf_kbf `s2n_rio_gf (g:tls_ghost) 0` `h1:H`;;

(* the heap part of the invariant at the state after the call: the shape    *)
(* and the blobs of the stuffers (buffer_in is as it was, empty, and the     *)
(* stuffer in is kept) and the rest by the blindness lemma for the owned     *)
(* blocks                                                                    *)

let rrt_ra_heap () : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let kept14 = rrt_rf_th "kept" in
  rrt_rf_put "kept"
    (rrt_pq_prove [("k",kept14)] (rrt_bn_kept_tm rrs_conn_pieces)
       (UNDISCH_TAC (concl kept14) THEN REWRITE_TAC[ALL] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[]));
  rrt_ok_stage_c ();
  let g1 = `s2n_rio_gf (g:tls_ghost) 0` in
  let prem = rrt_hb_premise () in
  let feq k bits = PROVE_HYP prem (rrs_bh_field_eq rrs_bh5_flags k bits) in
  let case = n "bdata = word 0" in
  let blk = MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
          ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ val len <= 16384")
             case in
  let blkf = rrt_pq_flatc blk in
  let bs0 = el 0 blkf and nb2 = el 2 blkf in
  let bit k = rrt_pq_prove [("a",eqv "bfl")]
    (rrt_parse (Printf.sprintf
       "bit %d bfl <=> bit %d (read (memory :> bytes8 (word_add conn \
          (word 1708))) s)" k k)) (ASM_REWRITE_TAC[]) in
  let a5 = n "read (memory :> bytes8 (word_add conn (word 1708))) s' = bfl" in
  let a33 = n "read (memory :> bytes64 (word_add conn (word 1672))) s' = \
               word 0"
  and a32 = n "read (memory :> bytes32 (word_add conn (word 1680))) s' = \
               word 0"
  and a31 = n "read (memory :> bytes32 (word_add conn (word 1684))) s' = \
               word 0"
  and a30 = n "read (memory :> bytes8 (word_add conn (word 1688))) s' = bg" in
  let rd bits k = parse_term (Printf.sprintf
    "read (memory :> bytes%d (word_add (conn:int64) (word %d))) (s:armstate)"
    bits k) in
  let id = rd 64 1712 and is = rd 32 1720 and ia = rd 32 1724
  and ifl = rd 8 1748 in
  let kept_sh = map (fun (k,b) -> feq k b)
    [1632,64; 1640,32; 1752,64; 1760,32; 1788,8; 1816,64; 1824,32;
     1872,64; 1880,32] in
  let kept_bl = map (fun (k,b) -> feq k b)
    [1632,64; 1640,32; 1644,32; 1668,8; 1752,64; 1760,32; 1764,32;
     1768,8; 1788,8; 1816,64; 1824,32; 1828,32; 1852,8] in
  let in_vals = [feq 1712 64; feq 1720 32; feq 1724 32; feq 1748 8] in
  let flat_of def part =
    rrt_pq_flatc (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (REWRITE_RULE [def; ALL; LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST]
         part)) in
  (* the parts at the state before; the blobs for the heap after the call *)
  let shape_s = n "s2n_int_shape conn s" in
  let blobs_s0 = n "s2n_int_blobs conn live h s" in
  let blobs_s = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                           `h1:H`; `s:armstate`] S2N_RRT_BLOBS_MONO)
                   (CONJ (rrt_rf_th "live_mono") blobs_s0) in
  let sh_fs = flat_of s2n_int_shape shape_s in
  let bl_fs = flat_of s2n_int_blobs blobs_s in
  let id_is = find (fun th -> aconv (concl th)
    (mk_imp(mk_eq(id,`word 0:int64`),mk_eq(is,`word 0:int32`)))) sh_fs in
  let shape' = rrt_fl_apply S2N_RRT_SHAPEG
    [`conn:int64`; `s:armstate`; `s':armstate`; `word 0:int64`;
     `word 0:int32`; `bfl:byte`; id; is]
    (kept_sh @ [a33; a32; a5; bit 0; feq 1712 64; feq 1720 32; id_is;
                EQT_ELIM(REWRITE_CONV[]
                  `(word 0:int64) = word 0 ==> (word 0:int32) = word 0`);
                shape_s]) in
  let in_cond = rrt_pq_prove (map (fun th -> ("f",th)) bl_fs)
    (vsubst [id,`id:int64`; is,`is:int32`; ia,`ia:int32`; ifl,`ifl:byte`;
             `h1:H`,`h':H`] rrt_fl_in)
    (ASM_REWRITE_TAC[]) in
  let bi_cond = rrt_pq_prove [("nb2",nb2)]
    (vsubst [`word 0:int64`,`bd:int64`; `word 0:int32`,`bs:int32`;
             `word 0:int32`,`ba:int32`; `bfl:byte`,`bfl':byte`;
             `h1:H`,`h':H`] rrt_fl_bi)
    (REWRITE_TAC[VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_REWRITE_TAC[]) in
  let blobs' = rrt_fl_apply S2N_RRT_BLOBSG
    [`conn:int64`; `live:H->(int64#num)list`; `h1:H`; `s:armstate`;
     `s':armstate`; `word 0:int64`; `word 0:int32`; `word 0:int32`;
     `bg:byte`; `bfl:byte`; id; is; ia; ifl]
    (kept_bl @ [a33; a32; a31; a30; a5; bit 0; bit 1] @ in_vals @
     rrt_pq_flatc bi_cond @ rrt_pq_flatc in_cond @ [blobs_s]) in
  (* the owned blocks: the blindness lemma Kx *)
  rrt_ok_hs_in ();
  let f1 = rrt_pq_prove [("a",a5); ("b",eqv "bfl")]
    (rrt_parse "(bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) \
                  s') <=> \
                 bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) \
                  s))")
    (ASM_REWRITE_TAC[]) in
  let bd0 = TRANS (SYM (rrt_rf_def "bdata")) case
  and bs0' = TRANS (SYM (rrt_rf_def "bsize")) bs0 in
  let f2 = rrt_pq_prove [("a",a33); ("b",a32); ("c",bd0); ("e",bs0')]
    (rrt_parse "((read (memory :> bytes64 (word_add conn (word 1672))) s' = \
                  read (memory :> bytes64 (word_add conn (word 1672))) s /\\ \
                  read (memory :> bytes32 (word_add conn (word 1680))) s' = \
                  read (memory :> bytes32 (word_add conn (word 1680))) s) \\/ \
                 (read (memory :> bytes64 (word_add conn (word 1672))) s = \
                  word 0 /\\ \
                  ~(read (memory :> bytes64 (word_add conn (word 1672))) s' \
                    = word 0) /\\ \
                  MEM (read (memory :> bytes64 (word_add conn \
                       (word 1672))) s', \
                       val(read (memory :> bytes32 (word_add conn \
                       (word 1680))) s')) (live h1) /\\ \
                  ALL (\\q:int64#num. nonoverlapping \
                      (read (memory :> bytes64 (word_add conn \
                       (word 1672))) s', \
                       val(read (memory :> bytes32 (word_add conn \
                       (word 1680))) s')) q) (live h)))")
    (DISJ1_TAC THEN ASM_REWRITE_TAC[]) in
  let f3 = rrt_pq_prove [("a",feq 1712 64); ("b",feq 1720 32);
                         ("c",feq 1748 8)]
    (rrt_parse "(~bit 0 (read (memory :> bytes8 (word_add conn (word 1748))) \
                  s') \\/ \
                 (bit 0 (read (memory :> bytes8 (word_add conn \
                  (word 1748))) s) /\\ \
                  read (memory :> bytes64 (word_add conn (word 1712))) s' = \
                  read (memory :> bytes64 (word_add conn (word 1712))) s /\\ \
                  read (memory :> bytes32 (word_add conn (word 1720))) s' = \
                  read (memory :> bytes32 (word_add conn (word 1720))) s))")
    (ASM_CASES_TAC (rrt_parse "bit 0 (read (memory :> bytes8 (word_add conn \
                      (word 1748))) s)") THENL
      [DISJ2_TAC THEN ASM_REWRITE_TAC[]; DISJ1_TAC THEN ASM_REWRITE_TAC[]]) in
  let js = [f1; f2; f3] in
  let kx = rrt_ok_kapply S2N_RRT_KX20 g1 `h1:H`
             (fun p -> find (fun th -> aconv (concl th) p) js) in
  let kxf = rrt_pq_flatc kx in
  let ms = mk_comb(`tls_ev_msgs`,
             mk_comb(mk_comb(`APPEND:tls_ev list->tls_ev list->tls_ev list`,
                             mk_comb(`tls_g_tr`,g1)),
                     mk_comb(`tls_g_fl`,g1))) in
  EQ_MP (SYM (SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
      `live:H->(int64#num)list`; `h1:H`; ms; `s':armstate`]
      S2N_MP_INT_HEAP_SPLIT))
    (end_itlist CONJ [shape'; blobs'; el 1 kxf]);;

(* the failed outcome *)

let rrt_ra_final () : tactic =
  let n x = rrt_rf_gets x in
  let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrt_rf_f) in
  let rest5 = rrt_rf_rest_shape_a () in
  let step_failed =
    MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
               `g:tls_ghost`; `0`] S2N_RRS_STEP_FAILED)
       (end_itlist CONJ
          [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
           n "tls_g_S g = tls_g_wire P g";
           prove(`0 <= LENGTH (tls_g_inp (g:tls_ghost))`, ARITH_TAC);
           MP (prove(`LENGTH (tls_g_rest (g:tls_ghost)) < 5
                      ==> LENGTH (tls_g_rest g) + 0 < 5`, ARITH_TAC))
              rest5]) in
  let kk = rrt_pq_flatc (REWRITE_RULE [s2n_rio_Kn; s2n_rio_Ka; s2n_rio_Kr]
                           (rrt_rf_th "kn_ka_kr")) in
  let env = rrt_rf_pick "s2n_srv_env" kk in
  let cfgok = rrt_rf_pick "s2n_cfg_ok" kk in
  let cfgrel = rrt_rf_pick "s2n_cfg_rel" kk in
  let srvheap = rrt_rf_pick "s2n_srv_heap" kk in
  let intheap0 = rrt_ra_heap () in
  let intheap = REWRITE_RULE (gfs @ [APPEND_NIL]) intheap0 in
  let cfg_s' = CONJUNCT1 (MP
    (n "read X0 s' = word 4294967295 ==> \
        read (memory :> bytes64 (word_add conn (word 8))) s' = cfgp /\\ \
        read (memory :> bytes8 (word_add conn (word 160))) s' = sid0")
    (n "read X0 s' = word 4294967295")) in
  let a29 = n "read (memory :> bytes (io,iol)) s' = st"
  and a202 = n "st = read (memory :> bytes (io,iol)) s"
  and a77 = n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g"
  and a76 = n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"
  and a37 = n "read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
               word 402653185" in
  EXISTS_TAC `s2n_rio_gf (g:tls_ghost) 0` THEN EXISTS_TAC `h1:H` THEN
  CONJ_TAC THENL [ACCEPT_TAC (n "read X0 s' = word 4294967295"); ALL_TAC] THEN
  REWRITE_TAC[s2n_rio_rdf] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "carved_repr"));
    ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "mem_hp"));
    ACCEPT_TAC env;
    REWRITE_TAC (a29 :: a202 :: a77 :: gfs @ [SUB_0; SUB_LIST_LENGTH]);
    REWRITE_TAC (a29 :: a202 :: a76 :: gfs @ [SUB_0; SUB_LIST_LENGTH]);
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[a37] THEN ACCEPT_TAC S2N_RRT_ALLOC_NOT_BLOCKED;
      ACCEPT_TAC step_failed;
      ACCEPT_TAC cfgok;
      ACCEPT_TAC cfgrel;
      ACCEPT_TAC srvheap;
      REWRITE_TAC[n "tls_g_fl g = []"; APPEND_NIL] THEN
      ACCEPT_TAC intheap;
      REWRITE_TAC[cfg_s'] THEN
      ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (rrt_rf_th "mem_hp")))]];;

let S2N_RRT_RDF_ALLOC = prove(S2N_RRT_RDF_ALLOC_STMT,
  rrt_rf_setup_tac THEN
  W(fun (asl,w) ->
    rrt_rf_prepare asl; rrt_ra_facts (); rrt_ra_final ()));;
