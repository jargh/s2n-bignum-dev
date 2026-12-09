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
  let kept14 = rrt_rf_th "kept" in
  rrt_rf_put "kept"
    (rrt_pq_prove [("k",kept14)] (rrt_bn_kept_tm rrs_conn_pieces)
       (UNDISCH_TAC (concl kept14) THEN REWRITE_TAC[ALL] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[]));
  rrt_fc_heap_view bz hp
    (n "read (memory :> bytes8 (word_add conn (word 1748))) s' = word 0")
    `word 0:byte` S2N_RRT_NBIT0_0 S2N_RRT_KX20 (rrt_fc_feq_prem ());;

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
