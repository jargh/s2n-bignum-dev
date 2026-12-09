(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: what the proofs of the       *)
(* outcomes in which the call changes AWS-LC's region (the error blinding,   *)
(* the open of a record: S2N_RRT_RDF_BAD, _CFAIL, S2N_RRT_RDOK) share: the  *)
(* table of the facts of the state (as s2n_rrt_rdf_common.ml has it for the  *)
(* outcomes that keep it), where the bytes that the callee keeps are those   *)
(* of the partition of the connection of the outcome (s2n_rrt_blind_n_       *)
(* lemmas.ml), and the regions of the client's record MAC and sequence       *)
(* number of the crypto parameters that the record parse uses (inside the    *)
(* regions that the blindness lemma for every outcome leaves out).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_blind_n_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_common.ml";;

(* the sequence number and the MAC state of the record parse are inside the *)
(* client's regions of the initial or the secure crypto parameters (W of    *)
(* the blindness lemma): a server parses the client's records with the      *)
(* initial parameters or the client's pointer, which is one of the two      *)

let S2N_RRT_WCP_OF = prove
 (`!(conn:int64) (s:armstate) (mode:int32) (apv:byte) (t:byte) (hc:bool)
    (ip:int64) (cp:int64) (spp:int64) (p:int64) (seqp:int64) (mac:int64).
     mode = word 0 /\
     ip = read (memory :> bytes64 (word_add conn (word 168))) s /\
     (cp = read (memory :> bytes64 (word_add conn (word 168))) s \/
      cp = read (memory :> bytes64 (word_add conn (word 176))) s) /\
     ~(p = word 0) /\
     p = s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp /\
     seqp = s2n_record_parse_peer_gcc13_O2 mode p 936 944 /\
     mac = s2n_record_parse_peer_gcc13_O2 mode p 40 472
     ==> EX (contained (seqp,8)) (s2n_rio_wcp conn s) /\
         EX (contained (mac,432)) (s2n_rio_wcp conn s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `p = read (memory :> bytes64 (word_add conn (word 168))) (s:armstate) \/
    p = read (memory :> bytes64 (word_add conn (word 176))) s`
   ASSUME_TAC THENL
   [UNDISCH_TAC
     `p = s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp` THEN
    REWRITE_TAC[s2n_record_parse_params_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    COND_CASES_TAC THEN DISCH_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_record_parse_params_gcc13_O2"))
      (concl th))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `seqp:int64`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `mac:int64`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `mode:int32`)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (fun th ->
    is_disj(concl th) &&
    can (find_term (fun t -> t = `p:int64`)) (concl th))) THEN
  REWRITE_TAC[s2n_rio_wcp; EX; s2n_fp_blko;
              s2n_record_parse_peer_gcc13_O2] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  ASM_REWRITE_TAC[CONTAINED_REFL]);;

(* the two predicates of the blocked type are the same *)

let S2N_RRT_RFC_DRV_BLOCKED = prove
 (`!e:int32. s2n_rfc_blocked_type e <=> s2n_drv_blocked_type e`,
  REWRITE_TAC[s2n_rfc_blocked_type; s2n_drv_blocked_type]);;

(* ------------------------------------------------------------------------- *)
(* The table of facts, as rrt_rf_prepare, for a partition pcs of the         *)
(* connection: the bytes that the callee keeps are those of its pieces that  *)
(* the postcondition gives (no region of AWS-LC, no sequence number, no MAC  *)
(* state).                                                                   *)
(* ------------------------------------------------------------------------- *)

let rrt_rn_prepare (pcs:(int*int*bool) list) (asl:(string*thm) list) : unit =
  rrt_rf_asl := asl; rrt_rf_f := [];
  rrt_rf_put "hy" (rrt_rf_get s2n_rio_hyps);
  rrt_rf_put "envf"
    (end_itlist CONJ
       (rrt_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 (rrt_rf_th "hy")))));
  let envf () = rrt_pq_flatc (rrt_rf_th "envf") in
  rrt_rf_put "hrepr" (rrt_rf_gets "heap_repr h s");
  rrt_rf_put "pw" (MP (SPECL rrt_rf_model_args S2N_RRS_MODEL_PW)
                      (CONJ (el 3 (envf())) (rrt_rf_th "hrepr")));
  rrt_rf_put "uniq" (MP (SPECL rrt_rf_model_args S2N_RRS_MODEL_UNIQ)
                        (CONJ (el 3 (envf())) (rrt_rf_th "hrepr")));
  rrt_rf_put "mem_conn" (rrt_rf_gets "MEM (conn,4280) (live h)");
  rrt_rf_put "mem_cfgp" (rrt_rf_gets "MEM (cfgp,552) (live h)");
  rrt_rf_put "mem_p" (rrt_rf_gets "MEM (p,952) (live h)");
  rrt_rf_put "distinct"
    (MP (SPECL [`conn:int64`; `cfgp:int64`; `p:int64`;
                `(live:H->(int64#num)list) h`] S2N_RRS_DISTINCT)
        (end_itlist CONJ
           (map rrt_rf_th ["uniq"; "mem_conn"; "mem_cfgp"; "mem_p"])));
  (* the bytes that the callee keeps, in the form of the blindness premise *)
  let kept_goal = rrt_bn_kept_tm pcs in
  let ths = map rrt_rf_piece (dest_list (rand kept_goal)) in
  rrt_rf_put "kept"
    (rrt_pq_prove (map (fun th -> ("p",th)) ths) kept_goal
       (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        ASM_REWRITE_TAC[]));
  (* the bits of the version byte that the callee keeps: both bytes (the    *)
  (* outcomes with the header incomplete or the allocation failed) or the   *)
  (* bits 1 to 7 of the second (the others)                                 *)
  let eqs = filter (fun th -> is_eq(concl th)) (map snd !rrt_rf_asl) in
  let a = `word_add conn (word 3585):int64` in
  rrt_rf_put "bits"
    (try MATCH_MP S2N_RRS_BITS
           (rrt_pq_chain eqs (rrt_rf_mk_bytes a `2` `s':armstate`)
                             (rrt_rf_mk_bytes a `2` `s:armstate`) 4)
     with Failure _ ->
       MATCH_MP S2N_RRT_BITS_VER
         (CONJ (rrt_rf_def "cvb")
               (rrt_rf_gets
                 "!i. 1 <= i /\\ i < 8 ==> \
                  (bit i (read (memory :> bytes8 \
                     (word_add conn (word 3586))) s') <=> bit i cvb)")));
  (* the frame of the callee, for the driver with the isv field 0 *)
  rrt_rf_put "frame"
    (REWRITE_RULE [rrt_rf_gets "~(isv = word 1)"; rrt_rf_eqv "regions2";
                   rrt_rf_eqv "sp2"; rrt_rf_eqv "skh"; rrt_rf_eqv "ssl2";
                   rrt_rf_eqv "rt"]
                  (rrt_rf_get rrt_t2frame_ss));
  (* s2n_int_heap of the entry state *)
  let k = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_mp_K" th) !rrt_rf_asl) in
  let heapk = find (rrt_rf_is_app "s2n_mp_heap_k")
                (rrt_pq_flatc (REWRITE_RULE [s2n_mp_K] k)) in
  let shape = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_int_shape" th)
                       !rrt_rf_asl) in
  let blobs = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_int_blobs" th)
                       !rrt_rf_asl) in
  let split = SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
     `live:H->(int64#num)list`; `h:H`;
     `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `s:armstate`]
     S2N_MP_INT_HEAP_SPLIT in
  rrt_rf_put "int_heap"
    (EQ_MP (SYM split) (end_itlist CONJ [shape; blobs; heapk]));;
