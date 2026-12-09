(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: fewer than five bytes of the *)
(* record header, the connection was closed or the callback failed           *)
(* (S2N_RRT_RDF_HDR_F of s2n_rrt_outcomes_spec.ml).                          *)
(*                                                                           *)
(* The callee has read m bytes of the input (m <= LENGTH of the input), the  *)
(* bytes pending and the m bytes are fewer than five, and returns -1 with an *)
(* error that is not of the blocked type (S2N_ERR_CLOSED or S2N_ERR_IO). The *)
(* ghost state of the outcome is s2n_rio_gf g m (the m bytes added to the    *)
(* bytes read and to the rest), and the heap is that of the callee: the one  *)
(* after the allocation of the block of buffer_in when the connection had    *)
(* none, or the heap before. The outcome is the failed one of s2n_rio_rdf:   *)
(* the machine fails (S2N_RRS_STEP_FAILED), the environment and the checks   *)
(* of the configuration hold at the state after the call by the blindness    *)
(* lemma (S2N_RRT_KBF), and the connection and the configuration are live    *)
(* blocks of the heap after the call.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_hdr_head.ml";;

(* the failed outcome *)

let rrt_hf_final (bz:bool) (hp:term) : tactic =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrt_rf_f) in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let m_le = rw (n "m <= LENGTH (inp st)") in
  let c1 = rrt_rf_get rrt_c1 in
  let le5 = rrt_pq_prove
    [("a",n "LENGTH (tls_g_rest g) = val hwc + ucnt"); ("b",c1)]
    (rrt_parse "LENGTH (tls_g_rest g) + m < 5") ASM_ARITH_TAC in
  let step_failed =
    MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
               `g:tls_ghost`; `m:num`] S2N_RRS_STEP_FAILED)
       (end_itlist CONJ
          [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
           n "tls_g_S g = tls_g_wire P g"; m_le; le5]) in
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
  (* the parts of the head invariant at the state after the call *)
  let head = rrt_hb_head bz hp in
  let hf = rrt_pq_flatc
    (REWRITE_RULE [s2n_drv_head; s2n_drv_inv; s2n_drv_core; s2n_drv_mem;
                   s2n_drv_int_core] head) in
  let norm = REWRITE_RULE (gfs @ [n "tls_g_fl g = []"; APPEND_NIL]) in
  let env = rrt_rf_pick "s2n_srv_env" hf in
  let cfgok = rrt_rf_pick "s2n_cfg_ok" hf in
  let cfgrel = rrt_rf_pick "s2n_cfg_rel" hf in
  let srvheap = rrt_rf_pick "s2n_srv_heap" hf in
  let intheap = norm (rrt_rf_pick "s2n_int_heap" hf) in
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

let rrt_hf_branch (bz:bool) : tactic =
  W(fun (asl,w) ->
    rrt_rf_prepare asl;
    let hp = rrt_hf_facts bz in
    rrt_hf_final bz hp);;

let S2N_RRT_RDF_HDR_F = prove(S2N_RRT_RDF_HDR_F_STMT,
  rrt_rf_setup_tac THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hh:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      rrt_pq_has_const "read" (concl th) &&
      can (find_term (fun t -> t = `1664`)) (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hq:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      can (find_term (fun t -> t = `1704`)) (concl th))) THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrt_hf_branch true; rrt_hf_branch false]);;
