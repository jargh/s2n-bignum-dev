(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ         *)
(* DRIVER: fewer than five bytes of the record header: what the proofs of    *)
(* the failed and of the blocked outcomes (S2N_RRS_RDF_N5F, S2N_RRS_RDF_N5B) *)
(* share.                                                                    *)
(*                                                                           *)
(* The heap of the outcome is the one of the callee: the one after the      *)
(* allocation of the block of buffer_in when the connection had none        *)
(* (bdata = word 0), or the heap before. rrs_n5_facts puts in the table of   *)
(* s2n_rrs_rdf_common.ml the facts of the case: the representation of the    *)
(* heap, the live blocks, the contents of the live blocks that the callee    *)
(* keeps, the fields of the ghost state of the m bytes read, and the parts   *)
(* Kn, Ka and Kr of the invariant (S2N_RRS_KBF).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_n5_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_common.ml";;

(* the error of the failed outcomes is not of the blocked type *)

let S2N_RRS_N5_NOT_BLOCKED = prove
 (`!e:int32. (e = word 134217728 \/ e = word 201326592 \/ e = word 67108864) /\
             ~(e = word 201326592)
             ==> ~s2n_drv_blocked_type e`,
  GEN_TAC THEN REWRITE_TAC[s2n_drv_blocked_type] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* the facts of the case: bdata = word 0 (the callee allocated the block of  *)
(* buffer_in: the heap is h1) or not (the heap is h)                         *)

let rrs_n5_facts (bz:bool) : term =
  let n x = rrs_rf_gets x in
  let hp = if bz then `h1:H` else `h:H` in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let ph0 = rrs_rf_get rrs_ph0 in
  let ph0' = rrs_pq_flatc
    (REWRITE_RULE [if bz then EQT_INTRO case else EQF_INTRO case] ph0) in
  let hrepr2 = if bz then el 0 ph0' else el 0 ph0' in
  rrs_rf_carved hp hrepr2;
  let mono =
    if bz then
      rrs_pq_prove [("a",REWRITE_RULE [rrs_rf_eqv "live2"] (el 1 ph0'))]
        `!x. MEM x (s2n_hsee_carves_live (live:H->(int64#num)list)
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))
             ==> MEM x (s2n_hsee_carves_live live
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h1:H))`
        (ASM_REWRITE_TAC[MEM] THEN MESON_TAC[])
    else
      rrs_pq_prove []
        `!x. MEM x (s2n_hsee_carves_live (live:H->(int64#num)list)
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))
             ==> MEM x (s2n_hsee_carves_live live
                     [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))`
        (MESON_TAC[]) in
  rrs_rf_put "carved_mono" mono;
  rrs_rf_live_mono hp mono;
  let goal = el 13 rrs_kbf_bfh in
  rrs_rf_put "livekept"
    (let th0 = CONV_RULE (DEPTH_CONV BETA_CONV)
         (REWRITE_RULE [rrs_rf_eqv "cont"; rrs_rf_eqv "live2";
                        rrs_rf_def "bdata"; rrs_rf_eqv "ball"]
            (rrs_rf_get (rrs_parse
               "ALL (\\blk. read (memory :> bytes blk) s' = cont blk) \
                (FILTER (\\b. ~(b = bdata,val ball)) (live2 h))"))) in
     EQ_MP (ALPHA (concl th0) goal) th0);
  rrs_rf_gf `m:num`;
  rrs_rf_kbf `s2n_rio_gf (g:tls_ghost) m` hp;
  hp;;
