(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ         *)
(* DRIVER: fewer than five bytes of the record header                        *)
(* (S2N_RRS_RDF_N5 of s2n_rrs_rdf_spec.ml).                                  *)
(*                                                                           *)
(* The callee has read m bytes of the input (m <= LENGTH of the input), the  *)
(* bytes pending and the m bytes are fewer than five, and returns -1: the    *)
(* connection was closed (S2N_ERR_CLOSED), the callback failed               *)
(* (S2N_ERR_IO) or the callback blocked (S2N_ERR_IO_BLOCKED). The ghost      *)
(* state of the outcome is s2n_rio_gf g m (the m bytes added to the bytes    *)
(* read and to the rest), and the heap is that of the callee: the one after  *)
(* the allocation of the block of buffer_in when the connection had none, or *)
(* the heap before. S2N_RRS_RDF_N5F is the failed outcome (closed, I/O):    *)
(* the machine fails (S2N_RRS_STEP_FAILED), the environment and the checks   *)
(* of the configuration hold at the state after the call by the blindness    *)
(* lemma (S2N_RRS_KBF), the relation of the configuration to AWS-LC's        *)
(* region, the heap part of the connection and s2n_int_heap hold there as    *)
(* well (S2N_RRS_IH5), the connection and the configuration are live blocks  *)
(* of the heap after the call. The blocked outcome is S2N_RRS_RDF_N5B        *)
(* (s2n_rrs_rdf_n5_spec.ml); S2N_RRS_RDF_N5 is the union.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_n5_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_n5b_proof.ml";;

(* the failed outcome *)

let rrs_n5f_final (bz:bool) (hp:term) : tactic =
  let n x = rrs_rf_gets x in
  let eqv x = rrs_rf_eqv x in
  let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrs_rf_f) in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let m_le = rw (n "m <= LENGTH (inp st)") in
  let c5 = n "val hwc + val bwc - val brc + m < 5" in
  let pend_th = MP (SPECL [`conn:int64`; `tls_g_rest g`; `s:armstate`;
      rrs_t2v "hwc"; rrs_t2v "bdata"; rrs_t2v "brc"; rrs_t2v "bwc";
      rrs_t2v "hb"; rrs_t2v "ub"] S2N_RRS_PEND)
    (end_itlist CONJ [n "s2n_srv_pending_in conn s = tls_g_rest g";
       n "LENGTH (tls_g_rest g) < 5"; eqv "hwc"; rrs_rf_def "bdata";
       eqv "brc"; eqv "bwc"; eqv "hb"; eqv "ub"]) in
  let len_rest = CONJUNCT2(CONJUNCT2 pend_th) in
  let le5 = rrs_pq_prove [("a",len_rest); ("b",c5)]
    (rrs_parse "LENGTH (tls_g_rest g) + m < 5") ASM_ARITH_TAC in
  let step_failed =
    MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
               `g:tls_ghost`; `m:num`] S2N_RRS_STEP_FAILED)
       (end_itlist CONJ
          [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
           n "tls_g_S g = tls_g_wire P g"; m_le; le5]) in
  let a28 = rrs_rf_get (rrs_parse
     "read (memory :> bytes32 (word_add conn (word 2120))) s' = word 1 /\\ \
      read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
      word 134217728 \\/ \
      read (memory :> bytes32 (word_add conn (word 2120))) s' = rcl /\\ \
      (read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
       word 201326592 \\/ \
       read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
       word 67108864)") in
  let err3 = rrs_pq_prove [("a",a28)]
    `read (memory :> bytes32 (word_add tlsb (word 32))) s' =
       word 134217728 \/
     read (memory :> bytes32 (word_add tlsb (word 32))) s' =
       word 201326592 \/
     read (memory :> bytes32 (word_add tlsb (word 32))) s' =
       word 67108864`
    (STRIP_ASSUME_TAC a28 THEN ASM_REWRITE_TAC[]) in
  let not_blocked = MP (SPEC `read (memory :> bytes32
        (word_add tlsb (word 32))) (s':armstate)` S2N_RRS_N5_NOT_BLOCKED)
    (CONJ err3 (rrs_rf_get (mk_neg rrs_n5_blk))) in
  let kn = rrs_rf_kn () in
  let env = rrs_rf_pick "s2n_srv_env" kn in
  let cfgok = rrs_rf_pick "s2n_cfg_ok" kn in
  (* the configuration and heap parts of the head invariant at the state *)
  (* after the call, from the instance of S2N_RRS_IH5                    *)
  let ih = (fun (facts,args) -> rrs_h5_instance S2N_RRS_IH5 args facts)
             (rrs_n5b_hfacts bz hp) in
  let cfg_rel = CONJUNCT1 ih and srv_heap = CONJUNCT1 (CONJUNCT2 ih)
  and int_heap = CONJUNCT2 (CONJUNCT2 ih) in
  let cfg_s' = CONJUNCT1 (MP
    (n "read X0 s' = word 4294967295 ==> \
        read (memory :> bytes64 (word_add conn (word 8))) s' = cfgp /\\ \
        read (memory :> bytes8 (word_add conn (word 160))) s' = sid0")
    (n "read X0 s' = word 4294967295")) in
  let a29 = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                   SUB_LIST (m,LENGTH (inp st) - m) (inp st)")
  and a30 = rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
  EXISTS_TAC `s2n_rio_gf (g:tls_ghost) m` THEN EXISTS_TAC hp THEN
  REWRITE_TAC[s2n_rio_rdf] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (CONJUNCT1 (rrs_rf_th "carved_repr"));
    ACCEPT_TAC (CONJUNCT1 (rrs_rf_th "mem_hp"));
    ACCEPT_TAC env;
    REWRITE_TAC (a29 :: gfs);
    REWRITE_TAC (a30 :: gfs);
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC not_blocked;
      ACCEPT_TAC step_failed;
      ACCEPT_TAC cfgok;
      ACCEPT_TAC cfg_rel;
      ACCEPT_TAC srv_heap;
      ACCEPT_TAC int_heap;
      REWRITE_TAC[cfg_s'] THEN
      ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (rrs_rf_th "mem_hp")))]];;

let rrs_n5f_branch (bz:bool) : tactic =
  W(fun (asl,w) ->
    rrs_rf_prepare asl;
    let hp = rrs_n5_facts bz in
    rrs_n5f_final bz hp);;

let S2N_RRS_RDF_N5F = prove(S2N_RRS_RDF_N5F_STMT,
  rrs_rf_setup_tac THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hh:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      rrs_pq_has_const "read" (concl th) &&
      can (find_term (fun t -> t = `1664`)) (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hq:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      can (find_term (fun t -> t = `1704`)) (concl th))) THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrs_n5f_branch true; rrs_n5f_branch false]);;

(* the union with the blocked outcome *)

let rec rrs_n5_chain_th th =
  if is_conj(concl th) then CONJUNCT1 th :: rrs_n5_chain_th (CONJUNCT2 th)
  else [th];;

let S2N_RRS_RDF_N5 = prove(S2N_RRS_RDF_N5_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ante ->
    ASM_CASES_TAC rrs_n5_blk THENL
     [ACCEPT_TAC
        (MP (SPEC_ALL S2N_RRS_RDF_N5B)
            (end_itlist CONJ (rrs_n5_chain_th ante @ [ASSUME rrs_n5_blk])));
      ACCEPT_TAC
        (MP (SPEC_ALL S2N_RRS_RDF_N5F)
            (end_itlist CONJ
               (rrs_n5_chain_th ante @ [ASSUME (mk_neg rrs_n5_blk)])))]));;
