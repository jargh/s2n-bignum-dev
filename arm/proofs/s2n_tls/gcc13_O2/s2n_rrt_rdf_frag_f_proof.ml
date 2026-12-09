(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the record is not complete   *)
(* (the header is, the fragment is not) and the connection was closed or    *)
(* the callback failed (S2N_RRT_RDF_FRAG_F of s2n_rrt_outcomes_spec.ml).     *)
(*                                                                           *)
(* The callee has read m bytes of the input and the bytes pending and the    *)
(* m bytes are at least the five of the header and fewer than the record     *)
(* (its length is that of the header of the stream), and returns -1 with an *)
(* error that is not of the blocked type. As for the header (s2n_rrt_rdf_    *)
(* hdr_f_proof.ml) the ghost state of the outcome is s2n_rio_gf g m and the *)
(* heap is that of the callee; the abstract machine fails (S2N_RRT_STEP_     *)
(* FAILED_G: the bytes are at most one record).                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_hdr_head.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_fail_common.ml";;

(* the heap part of the invariant at the state after the call, for the      *)
(* case bz of the allocation of the block of buffer_in: the shape and the   *)
(* blobs of the stuffers (buffer_in has the block, the flags marked, and in *)
(* is the view of the fragment: s2n_rrt_fail_lemmas.ml) and the rest by the *)
(* blindness lemma for the owned blocks                                     *)

let rrt_ff_heap (bz:bool) (hp:term) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let kept14 = rrt_rf_th "kept" in
  rrt_rf_put "kept"
    (rrt_pq_prove [("k",kept14)] (rrt_bn_kept_tm rrs_conn_pieces)
       (UNDISCH_TAC (concl kept14) THEN REWRITE_TAC[ALL] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[]));
  rrt_ok_stage_c ();
  let g1 = `s2n_rio_gf (g:tls_ghost) m` in
  let prem = rrt_ok_premise_th () in
  (* the facts F1 to F3 of the antecedent of the lemma Kx (they also give   *)
  (* the facts of the new block, when the callee allocated one)             *)
  rrt_ok_hs_in ();
  let a4 = n "read (memory :> bytes8 (word_add conn (word 1748))) s' = \
              word 0" in
  let js = rrt_ok_kx_facts_g bz a4 S2N_RRT_NBIT0_0 in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let sc = if bz then EQT_INTRO case else EQF_INTRO case in
  let ph0 = rrt_pq_flatc (REWRITE_RULE [sc] (rrt_rf_get rrt_ph0)) in
  let (fits,bnd,nz) = rrt_fc_room bz in
  let hyps = rrt_pq_flatc
    (if bz then
       MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
              ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ \
              val len <= 16384") case
     else
       MP (n "~(bdata = word 0) ==> \
              MEM (bdata,val ball) (live2 h) /\\ val bsize <= val ball /\\ \
              val bdata + val bsize < 2 EXP 64 /\\ 5 <= val bsize /\\ \
              val len <= val bsize") case) in
  (* the values of the blob of buffer_in *)
  let (bdv,bsv,bav,bgv) =
    if bz then (`pb:int64`,`word 16384:int32`,`word 16384:int32`,
                rrt_fc_rd 8 1688 "s'")
    else (`bdata:int64`,`bsize:int32`,`ball:int32`,`bg:byte`) in
  let ph = if bz then (fun i -> el (i+1) ph0) else (fun i -> el i ph0) in
  let b1672 = ph 1 and b1680 = ph 2 and b1684 = ph 3 in
  let b1688 = if bz then REFL bgv else ph 4 in
  let a6 = n "read (memory :> bytes8 (word_add conn (word 1708))) s' = \
              word_or bfl (word 4)" in
  let bflv = `word_or bfl (word 4):byte` in
  let bit k = rrt_pq_prove [("a",eqv "bfl")]
    (rrt_parse (Printf.sprintf
       "bit %d (word_or bfl (word 4)) <=> bit %d (read (memory :> bytes8 \
          (word_add conn (word 1708))) s)" k k))
    (REWRITE_TAC[S2N_RRT_BIT0_OR4; S2N_RRT_BIT1_OR4] THEN ASM_REWRITE_TAC[]) in
  let a37 = n "read (memory :> bytes64 (word_add conn (word 1712))) s' = \
               word_add bd (word off)"
  and a36 = n "read (memory :> bytes32 (word_add conn (word 1720))) s' = \
               word_zx len"
  and a5 = n "read (memory :> bytes32 (word_add conn (word 1724))) s' = \
              word 0" in
  let idv = `word_add (bd:int64) (word (off:num)):int64`
  and isv = `word_zx (len:int16):int32`
  and iav = `word 0:int32` and iflv = `word 0:byte` in
  (* the parts at the state before *)
  let shape_s = n "s2n_int_shape conn s" in
  let blobs_s0 = n "s2n_int_blobs conn live h s" in
  let blobs_s =
    if bz then MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                          `h1:H`; `s:armstate`] S2N_RRT_BLOBS_MONO)
                  (CONJ (rrt_rf_th "live_mono") blobs_s0)
    else blobs_s0 in
  let bl_fs = rrt_fc_flat s2n_int_blobs blobs_s0 in
  (* the conditions *)
  let bd_nz0 =
    if bz then rrt_rf_th "c5"
    else case in
  let bs_c = rrt_pq_prove [("c",bd_nz0)]
    (if bz then `(pb:int64) = word 0 ==> (word 16384:int32) = word 0`
     else `(bdata:int64) = word 0 ==> (bsize:int32) = word 0`)
    (ASM_REWRITE_TAC[]) in
  let is_c = rrt_pq_prove [("nz",nz)]
    `(word_add (bd:int64) (word (off:num)):int64) = word 0 ==>
     (word_zx (len:int16):int32) = word 0`
    (ASM_REWRITE_TAC[]) in
  (* the conditions on the blob of buffer_in (BI) and of in (IN) *)
  let bdef = rrt_rf_def "bdata" in
  let bi =
    if bz then
      rrt_pq_prove
        [("c5",rrt_rf_th "c5"); ("mem",rrt_rf_th "mem_pb");
         ("nb",CONJUNCT1 (rrt_rf_th "nb")); ("g",el 5 ph0)]
        (vsubst [bdv,`bd:int64`; bsv,`bs:int32`; bav,`ba:int32`;
                 bgv,`bg:byte`; bflv,`bfl':byte`; hp,`h':H`] rrt_fl_bi)
        (REWRITE_TAC[rrs_val16384; LE_REFL] THEN ASM_REWRITE_TAC[] THEN
         CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[])
    else begin
      let case' = REWRITE_RULE [bdef] case in
      let blf = rrt_fc_flat s2n_int_blobs blobs_s0 in
      let mem_h = CONJUNCT1 (REWRITE_RULE [eqv "live2"; S2N_HSEE_CARVES_LIVE]
                               (el 0 hyps)) in
      let imp_with k = find (fun th -> is_imp(concl th) &&
        aconv (lhand(concl th)) (concl case') &&
        can (find_term (fun u -> u = k)) (concl th)) blf in
      let bg_bit = REWRITE_RULE [SYM (rrt_rf_def "bg")]
                     (MP (imp_with `1688`) case') in
      let big = REWRITE_RULE [SYM (rrt_rf_def "bsize")]
                  (MP (imp_with `16384`) case') in
      rrt_pq_prove
        [("c",case); ("mem",mem_h); ("a",el 1 hyps); ("b",el 2 hyps);
         ("g",bg_bit); ("big",big)]
        (vsubst [bdv,`bd:int64`; bsv,`bs:int32`; bav,`ba:int32`;
                 bgv,`bg:byte`; bflv,`bfl':byte`; hp,`h':H`] rrt_fl_bi)
        (ASM_REWRITE_TAC[])
    end in
  let vadd = MP (SPECL [`bd:int64`; `off:num`] S2N_RRT_VAL_ADD)
    (rrt_pq_prove [("b",bnd); ("f",fits)] (rrt_parse "val bd + off < 2 EXP 64")
       ASM_ARITH_TAC) in
  let in_c = rrt_pq_prove
    [("v",vadd); ("z",SPEC `len:int16` S2N_RRT_VAL_ZX16); ("b",bnd);
     ("f",fits); ("n",S2N_RRT_NBIT0_0)]
    (vsubst [idv,`id:int64`; isv,`is:int32`; iav,`ia:int32`;
             iflv,`ifl:byte`; hp,`h':H`] rrt_fl_in)
    (ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  let vals_b = [b1672; b1680; b1684; b1688; a6; bit 0; bit 1] in
  let vals_i = [a37; a36; a5; a4] in
  let (shape',blobs') =
    rrt_fc_parts hp rrt_ok_flags prem bdv bsv bav bgv bflv idv isv iav iflv
      vals_b vals_i [bs_c; is_c] bi in_c shape_s blobs_s in
  (* the owned blocks: the blindness lemma Kx *)
  let kx = rrt_ok_kapply S2N_RRT_KX20 g1 hp
             (fun p -> find (fun th -> aconv (concl th) p) js) in
  let kxf = rrt_pq_flatc kx in
  let ms = mk_comb(`tls_ev_msgs`,
             mk_comb(mk_comb(`APPEND:tls_ev list->tls_ev list->tls_ev list`,
                             mk_comb(`tls_g_tr`,g1)),
                     mk_comb(`tls_g_fl`,g1))) in
  EQ_MP (SYM (SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
      `live:H->(int64#num)list`; hp; ms; `s':armstate`]
      S2N_MP_INT_HEAP_SPLIT))
    (end_itlist CONJ [shape'; blobs'; el 1 kxf]);;

(* the failed outcome *)

let rrt_ff_final (bz:bool) (hp:term) : tactic =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrt_rf_f) in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let m_le = rw (n "m <= LENGTH (inp st)") in
  let not_c1 = rrt_rf_get rrt_not_c1 in
  let c3 = rrt_rf_get rrt_c3 in
  let s8 = n "LENGTH (tls_g_rest g) = val hwc + ucnt" in
  let stream_eq = rrt_rf_stream_eq () in
  let ge5 = rrt_pq_prove [("a",s8); ("b",not_c1)]
    (rrt_parse "5 <= LENGTH (tls_g_rest g) + m") ASM_ARITH_TAC in
  let ge5s = rrt_pq_prove [("a",ge5); ("b",m_le)]
    (rrt_parse "5 <= LENGTH (APPEND (tls_g_rest g) (tls_g_inp g))")
    (REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC) in
  let len_val = rrt_rf_len_val stream_eq ge5s in
  let lenf = MP (SPECL [`tls_g_rest g`; `tls_g_inp g`; `m:num`]
                       S2N_RRT_LEN_FIELD) (CONJ m_le ge5) in
  let lm = MP (SPECL [`tls_g_inp g`; `m:num`] S2N_RRS_LENGTH_PREFIX) m_le in
  let atmost = rrt_pq_prove
    [("a",s8); ("b",c3); ("c",len_val); ("d",lenf); ("e",lm)]
    (rrt_parse "tls_rec_atmost_one \
                (APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g)))")
    (REWRITE_TAC[tls_rec_atmost_one] THEN DISJ2_TAC THEN
     REWRITE_TAC[LENGTH_APPEND; lenf; GSYM len_val; lm] THEN ASM_ARITH_TAC) in
  let step_failed =
    MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
               `g:tls_ghost`; `m:num`] S2N_RRT_STEP_FAILED_G)
       (end_itlist CONJ
          [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
           n "tls_g_S g = tls_g_wire P g"; m_le; atmost]) in
  let a28 = rrt_rf_get (rrt_parse
     "read (memory :> bytes32 (word_add conn (word 2120))) s' = word 1 /\\ \
      read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
      word 134217728 \\/ \
      read (memory :> bytes32 (word_add conn (word 2120))) s' = rcl /\\ \
      (read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
       word 201326592 \\/ \
       read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
       word 67108864)") in
  let err3 = rrt_pq_prove [("a",a28)]
    `read (memory :> bytes32 (word_add tlsb (word 32))) s' =
       word 134217728 \/
     read (memory :> bytes32 (word_add tlsb (word 32))) s' =
       word 201326592 \/
     read (memory :> bytes32 (word_add tlsb (word 32))) s' =
       word 67108864`
    (STRIP_ASSUME_TAC a28 THEN ASM_REWRITE_TAC[]) in
  let not_blocked = MP (SPEC `read (memory :> bytes32
        (word_add tlsb (word 32))) (s':armstate)` S2N_RRT_NOT_BLOCKED)
    (CONJ err3 (rrt_rf_get (mk_neg rrt_blk))) in
  let kk = rrt_pq_flatc (REWRITE_RULE [s2n_rio_Kn; s2n_rio_Ka; s2n_rio_Kr]
                           (rrt_rf_th "kn_ka_kr")) in
  let env = rrt_rf_pick "s2n_srv_env" kk in
  let cfgok = rrt_rf_pick "s2n_cfg_ok" kk in
  let cfgrel = rrt_rf_pick "s2n_cfg_rel" kk in
  let srvheap = rrt_rf_pick "s2n_srv_heap" kk in
  let intheap = REWRITE_RULE (gfs @ [APPEND_NIL]) (rrt_ff_heap bz hp) in
  let cfg_s' = CONJUNCT1 (MP
    (n "read X0 s' = word 4294967295 ==> \
        read (memory :> bytes64 (word_add conn (word 8))) s' = cfgp /\\ \
        read (memory :> bytes8 (word_add conn (word 160))) s' = sid0")
    (n "read X0 s' = word 4294967295")) in
  let a29 = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                   SUB_LIST (m,LENGTH (inp st) - m) (inp st)")
  and a30 = rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
  EXISTS_TAC `s2n_rio_gf (g:tls_ghost) m` THEN EXISTS_TAC hp THEN
  CONJ_TAC THENL [ACCEPT_TAC (n "read X0 s' = word 4294967295"); ALL_TAC] THEN
  REWRITE_TAC[s2n_rio_rdf] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "carved_repr"));
    ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "mem_hp"));
    ACCEPT_TAC env;
    REWRITE_TAC (a29 :: gfs);
    REWRITE_TAC (a30 :: gfs);
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC not_blocked;
      ACCEPT_TAC step_failed;
      ACCEPT_TAC cfgok;
      ACCEPT_TAC cfgrel;
      ACCEPT_TAC srvheap;
      REWRITE_TAC[n "tls_g_fl g = []"; APPEND_NIL] THEN
      ACCEPT_TAC intheap;
      REWRITE_TAC[cfg_s'] THEN
      ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (rrt_rf_th "mem_hp")))]];;

let rrt_ff_branch (bz:bool) : tactic =
  W(fun (asl,w) ->
    rrt_rf_prepare asl;
    let hp = rrt_hf_facts bz in
    rrt_ff_final bz hp);;

let S2N_RRT_RDF_FRAG_F = prove(S2N_RRT_RDF_FRAG_F_STMT,
  rrt_rf_setup_tac THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrt_ff_branch true; rrt_ff_branch false]);;
