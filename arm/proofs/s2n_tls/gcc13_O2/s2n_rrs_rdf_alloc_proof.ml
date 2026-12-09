(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ         *)
(* DRIVER: the failure of the allocation of the input buffer                 *)
(* (S2N_RRS_RDF_ALLOC of s2n_rrs_rdf_spec.ml).                               *)
(*                                                                           *)
(* The callee returns -1 with errno S2N_ERR_ALLOC, the heap is the one the   *)
(* allocator leaves after the failed allocation (its live blocks are those   *)
(* before), and it keeps the connection (but the cursors), the input and the *)
(* output of the callbacks' region. The outcome is the failed one of         *)
(* s2n_rio_rdf, with the ghost state of no bytes read (s2n_rio_gf g 0): the  *)
(* error is not of the blocked type, the abstract machine fails (S2N_RRS_    *)
(* STEP_FAILED), the configuration is the one at the entry, the environment  *)
(* and the checks of the configuration hold at the state after the call by   *)
(* the blindness lemma (S2N_RRS_KBF), and the connection and the             *)
(* configuration are live blocks of the heap after the call (the carved     *)
(* model of the callee).                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_common.ml";;

let S2N_RRS_ALLOC_NOT_BLOCKED = prove
 (`~s2n_drv_blocked_type (word 402653185:int32)`,
  REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the facts of the failure of the allocation *)

let rrs_ra_facts () : unit =
  let n x = rrs_rf_gets x in
  rrs_rf_carved `h1:H` (n "heap_repr2 h1 s'");
  rrs_rf_put "carved_mono"
    (rrs_pq_prove [("a",REWRITE_RULE [rrs_rf_eqv "live2"]
                          (n "live2 h1 = live2 h"))]
      `!x. MEM x (s2n_hsee_carves_live (live:H->(int64#num)list)
                   [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))
           ==> MEM x (s2n_hsee_carves_live live
                   [conn:int64,4280; cfgp:int64,552; p:int64,952] (h1:H))`
      (ASM_REWRITE_TAC[]));
  rrs_rf_live_mono `h1:H` (rrs_rf_th "carved_mono");
  let goal = el 13 rrs_kbf_bfh in
  rrs_rf_put "livekept"
    (let a34 = n "ALL (\\blk. read (memory :> bytes blk) s' = cont blk) \
                  (live2 h)" in
     let th0 = CONV_RULE (DEPTH_CONV BETA_CONV)
                 (REWRITE_RULE [rrs_rf_eqv "cont"; rrs_rf_eqv "live2"] a34) in
     let qq = rand(rator(rand goal)) in
     let th1 = SPEC qq (MATCH_MP S2N_RRS_ALL_FILTER th0) in
     EQ_MP (ALPHA (concl th1) goal) th1);
  rrs_rf_gf `0`;
  rrs_rf_kbf `s2n_rio_gf (g:tls_ghost) 0` `h1:H`;;

let rrs_ra_final () : tactic =
  let n x = rrs_rf_gets x in
  let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrs_rf_f) in
  let step_failed =
    MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
               `g:tls_ghost`; `0`] S2N_RRS_STEP_FAILED)
       (end_itlist CONJ
          [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
           n "tls_g_S g = tls_g_wire P g";
           prove(`0 <= LENGTH (tls_g_inp (g:tls_ghost))`, ARITH_TAC);
           MP (prove(`LENGTH (tls_g_rest (g:tls_ghost)) < 5
                      ==> LENGTH (tls_g_rest g) + 0 < 5`, ARITH_TAC))
              (n "LENGTH (tls_g_rest g) < 5")]) in
  let kn = rrs_rf_kn () in
  let env = rrs_rf_pick "s2n_srv_env" kn in
  let cfgok = rrs_rf_pick "s2n_cfg_ok" kn in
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
  REWRITE_TAC[s2n_rio_rdf] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (CONJUNCT1 (rrs_rf_th "carved_repr"));
    ACCEPT_TAC (CONJUNCT1 (rrs_rf_th "mem_hp"));
    ACCEPT_TAC env;
    REWRITE_TAC (a29 :: a202 :: a77 :: gfs @ [SUB_0; SUB_LIST_LENGTH]);
    REWRITE_TAC (a29 :: a202 :: a76 :: gfs @ [SUB_0; SUB_LIST_LENGTH]);
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[a37] THEN ACCEPT_TAC S2N_RRS_ALLOC_NOT_BLOCKED;
      ACCEPT_TAC step_failed;
      ACCEPT_TAC cfgok;
      REWRITE_TAC[cfg_s'] THEN
      ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (rrs_rf_th "mem_hp")))]];;

let S2N_RRS_RDF_ALLOC = prove(S2N_RRS_RDF_ALLOC_STMT,
  rrs_rf_setup_tac THEN
  W(fun (asl,w) ->
    rrs_rf_prepare asl; rrs_ra_facts (); rrs_ra_final ()));;
