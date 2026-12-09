(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: fewer than five bytes of the *)
(* record header, the callback blocked (S2N_RRT_RDF_HDR_B of                 *)
(* s2n_rrt_outcomes_spec.ml).                                                *)
(*                                                                           *)
(* The outcome is the blocked one of s2n_rio_rdf, with the ghost state of    *)
(* the m bytes read (s2n_rio_gf g m) and the heap of the callee: the        *)
(* machine waits (S2N_RRS_STEP_BLOCKED: the input is exhausted when the      *)
(* callback is fair) and the head invariant holds at the state after the     *)
(* call, by S2N_RRS_HEAD5 of s2n_rrs_head5_proof.ml (the head invariant at   *)
(* the state after a short read, from the invariant at the entry and the     *)
(* facts of the postcondition of the callee: the new values of the cursors,  *)
(* of the blob of buffer_in and of the counter wire_bytes_in, the pieces of  *)
(* the connection that it keeps and the agreement of the bytes outside the   *)
(* written regions: the premises are those of the blindness premise lemma    *)
(* S2N_RRT_BLIND_F for the frame of T2).                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_hdr_head.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_helpers.ml";;

(* the blocked outcome *)

let rrt_hb_final (bz:bool) : tactic =
  W(fun (asl,w) ->
    rrt_rf_prepare asl;
    let hp = rrt_hf_facts bz in
    let n x = rrt_rf_gets x in
    let eqv x = rrt_rf_eqv x in
    let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrt_rf_f) in
    let head = rrt_hb_head bz hp in
    let blk = rrt_rf_get rrt_blk in
    let eloc = MP (n "read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
                      word 201326592 ==> read (memory :> bytes32 eloc) s' = \
                      word 11") blk in
    let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
      n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
      n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
    let m_le = rw (n "m <= LENGTH (inp st)") in
    let c1 = rrt_rf_get rrt_c1 in
    let le5 = rrt_pq_prove
      [("a",n "LENGTH (tls_g_rest g) = val hwc + ucnt"); ("b",c1)]
      (rrt_parse "LENGTH (tls_g_rest g) + m < 5") ASM_ARITH_TAC in
    let inp_tie = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                         SUB_LIST (m,LENGTH (inp st) - m) (inp st)") in
    let fair = rrt_pq_prove
      [("a",rw (REWRITE_RULE [eqv "fair"]
           (n "fair /\\ read (memory :> bytes32 (word_add tlsb (word 32))) \
               s' = word 201326592 ==> \
               inp (read (memory :> bytes (io,iol)) s') = []")));
       ("b",blk); ("c",inp_tie)]
      (rrt_parse "fair_r ==> SUB_LIST (m,LENGTH (tls_g_inp g) - m) \
                  (tls_g_inp g) = []") (ASM_MESON_TAC[]) in
    let step_blocked =
      MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
                 `g:tls_ghost`; `m:num`] S2N_RRS_STEP_BLOCKED)
         (end_itlist CONJ
            [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
             n "tls_g_S g = tls_g_wire P g"; m_le; le5; fair]) in
    let kn = rrt_rf_kn () in
    let env = rrt_rf_pick "s2n_srv_env" kn in
    let a29 = inp_tie
    and a30 = rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
    EXISTS_TAC `s2n_rio_gf (g:tls_ghost) m` THEN EXISTS_TAC hp THEN
    CONJ_TAC THENL [ACCEPT_TAC (n "read X0 s' = word 4294967295");
                    ALL_TAC] THEN
    REWRITE_TAC[s2n_rio_rdf] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "carved_repr"));
      ACCEPT_TAC (CONJUNCT1 (rrt_rf_th "mem_hp"));
      ACCEPT_TAC env;
      REWRITE_TAC (a29 :: gfs);
      REWRITE_TAC (a30 :: gfs);
      DISJ1_TAC THEN REPEAT CONJ_TAC THEN
      FIRST (map ACCEPT_TAC ([blk; eloc; step_blocked; head] @ gfs))]);;

let S2N_RRT_RDF_HDR_B = prove(S2N_RRT_RDF_HDR_B_STMT,
  rrt_rf_setup_tac THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hh:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      rrt_pq_has_const "read" (concl th) &&
      can (find_term (fun t -> t = `1664`)) (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hq:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      can (find_term (fun t -> t = `1704`)) (concl th))) THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrt_hb_final true; rrt_hb_final false]);;
