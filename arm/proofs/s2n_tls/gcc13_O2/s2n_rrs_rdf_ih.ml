(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE FAILED AND BLOCKED OUTCOMES OF THE CALL OF s2n_read_full_record IN    *)
(* THE SPECIAL CASES OF THE READ DRIVER: the facts about the state after the *)
(* call that the instances of the lemmas of the head invariant after a short *)
(* read (S2N_RRS_HEAD5 and S2N_RRS_IH5) need: the agreement premise (the     *)
(* bytes outside the regions that the callee writes, except the free bytes   *)
(* of the allocator, are as before) and the bytes of the connection outside  *)
(* the pieces that it writes, from the table of facts of the common tactics  *)
(* of the failed and blocked outcomes and the postcondition of the callee.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_ih5_proof.ml";;

(* the agreement premise: the conclusion of the blindness premise lemma *)

let rrs_n5b_agr () : thm =
  let hyl = rrs_pq_flatc (rrs_rf_th "hy") in
  let envf = rrs_pq_flatc (rrs_rf_th "envf") in
  let bfh = [el 0 envf; el 1 envf; el 2 envf;
             (fun l -> CONJ (find (fun th -> concl th = `256 <= cbw`) l)
                  (find (fun th -> concl th = `cbw <= 120000`) l)) hyl] @
            map (fun i -> rrs_rf_get (el i rrs_kbf_bfh)) [4;5;6;7;8;9] @
            [rrs_rf_th "pw";
             EQ_MP (SYM rrs_kbf_frame_eq) (rrs_rf_th "frame");
             rrs_rf_th "kept"; rrs_rf_th "livekept"] in
  MP (SPEC_ALL S2N_RRS_BLIND_F) (end_itlist CONJ bfh);;

(* the bytes of a kept region, also from a 32-bit field *)

let rrs_rf_mk_b32 a st =
  subst [a,`a:int64`; st,`st:armstate`]
    `read (memory :> bytes32 (a:int64)) (st:armstate)`;;

let rrs_n5b_piece (r:term) : thm =
  try rrs_rf_piece r with Failure _ ->
    let (a,n) = dest_pair r in
    let eqs = filter (fun th -> is_eq(concl th)) (map snd !rrs_rf_asl) in
    MATCH_MP S2N_RRS_B32_KEEP
      (rrs_pq_chain eqs (rrs_rf_mk_b32 a `s':armstate`)
                        (rrs_rf_mk_b32 a `s:armstate`) 4);;

(* the bytes of the connection outside the pieces that the call writes *)

let rrs_n5b_premise () : thm =
  let kp = rand(concl(REWRITE_CONV[WORD_ADD_0]
             (rrs_bh_kept_tm rrs_bh5_flags `conn:int64`))) in
  let ths = map rrs_n5b_piece (dest_list kp) in
  let kept5 = rrs_pq_prove (map (fun th -> ("p",th)) ths)
    (mk_comb(mk_comb(rrs_bh_all_c,
       `\r:int64#num. read (memory :> bytes r) (s':armstate) =
                      read (memory :> bytes r) (s:armstate)`),kp))
    (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     ASM_REWRITE_TAC[]) in
  MP (SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
            (rrs_bh_connk_of rrs_bh5_flags)) kept5;;

(* an instance of a lemma of the head invariant after a short read: its      *)
(* hypotheses are found in the facts given, the table and the assumptions   *)

let rrs_h5_instance (th:thm) (args:term list) (facts:thm list) : thm =
  let inst = SPECL args th in
  MP inst (rrs_h5_pc (facts @ map snd !rrs_rf_asl @ map snd !rrs_rf_f)
             (fst(dest_imp(concl inst))));;
