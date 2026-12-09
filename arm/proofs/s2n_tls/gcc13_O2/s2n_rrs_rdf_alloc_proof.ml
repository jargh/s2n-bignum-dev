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
(* the blindness lemma (S2N_RRS_KBF), the relation of the configuration to   *)
(* AWS-LC's region, the heap part of the connection and s2n_int_heap hold    *)
(* there as well (S2N_RRS_IH5: the callee leaves the blob of buffer_in NULL *)
(* and its cursors at 0, those of header_in as they were), and the           *)
(* connection and the configuration are live blocks of the heap after the    *)
(* call (the carved model of the callee).                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_ih.ml";;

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

(* the configuration and heap parts of the head invariant after the failure: *)
(* the instance of S2N_RRS_IH5 for the old blob of buffer_in (NULL), the     *)
(* cursors of buffer_in at 0 and those of header_in as they were             *)

let rrs_ra_ih () : thm =
  let n x = rrs_rf_gets x in
  let eqv x = rrs_rf_eqv x in
  let asl = !rrs_rf_asl in
  let sub t = vsubst [rrs_parse "val hwc",`n1:num`;
                      rrs_parse "val hhwm",`hh:num`;
                      `0`,`w:num`; `0`,`hq:num`] t in
  let curs = map (fun t -> rrs_pq_prove asl (sub t)
      (REWRITE_TAC[WORD_VAL] THEN FIRST_ASSUM ACCEPT_TAC))
      rrs_bh5_curs in
  let a94c = rrs_pq_flatc
    (MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
            ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5")
        (n "bdata = word 0")) in
  let arith = rrs_pq_prove
    [("a",n "val hwc <= val hhwm"); ("b",n "val hhwm <= 5");
     ("c",el 4 a94c); ("d",eqv "hwc")] (sub (hd rrs_bh5_arith))
    (REWRITE_TAC[GSYM (eqv "hwc")] THEN REPEAT CONJ_TAC THEN
     ASM_ARITH_TAC) in
  let bdef = rrs_rf_def "bdata" and case = n "bdata = word 0" in
  let old_of d z = TRANS (SYM d) z in
  let f1672 = TRANS (n "read (memory :> bytes64 (word_add conn (word 1672))) \
                        s' = word 0") (SYM (old_of bdef case))
  and f1680 = TRANS (n "read (memory :> bytes32 (word_add conn (word 1680))) \
                        s' = word 0") (SYM (old_of (eqv "bsize") (el 0 a94c)))
  and f1684 = TRANS (n "read (memory :> bytes32 (word_add conn (word 1684))) \
                        s' = word 0") (SYM (old_of (eqv "ball") (el 1 a94c)))
  and f1688 = TRANS (n "read (memory :> bytes8 (word_add conn (word 1688))) \
                        s' = bg") (eqv "bg") in
  let le0 = SPEC (rrs_parse "val (read (memory :> bytes32 (word_add conn \
                              (word 1680))) s)") LE_0 in
  let goal = vsubst [`h1:H`,`h':H`; `pb:int64`,`nd:int64`; `0`,`hq:num`]
                    rrs_h5_caseab in
  let caseb = rrs_pq_prove [("a",f1672); ("b",f1680); ("c",f1684);
                            ("d",f1688); ("e",le0)] goal
    (DISJ2_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let f1708 = TRANS
    (n "read (memory :> bytes8 (word_add conn (word 1708))) s' = bfl")
    (eqv "bfl") in
  let facts = [rrs_rf_th "hy"; rrs_rf_get (rrs_h5_head "h" "g" "s");
               rrs_rf_th "hrepr"; rrs_rf_th "live_mono"; rrs_n5b_agr ();
               rrs_n5b_premise (); f1708; caseb; arith] @ curs in
  let args = s2n_rio_vars @ [`h1:H`; `s:armstate`; `s':armstate`; `0`;
    `pb:int64`; rrs_parse "val hwc"; rrs_parse "val hhwm"; `0`; `0`] in
  rrs_h5_instance S2N_RRS_IH5 args facts;;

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
  let ih = rrs_ra_ih () in
  let cfg_rel = CONJUNCT1 ih and srv_heap = CONJUNCT1 (CONJUNCT2 ih)
  and int_heap = CONJUNCT2 (CONJUNCT2 ih) in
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
      ACCEPT_TAC cfg_rel;
      ACCEPT_TAC srv_heap;
      ACCEPT_TAC int_heap;
      REWRITE_TAC[cfg_s'] THEN
      ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (rrs_rf_th "mem_hp")))]];;

let S2N_RRS_RDF_ALLOC = prove(S2N_RRS_RDF_ALLOC_STMT,
  rrs_rf_setup_tac THEN
  W(fun (asl,w) ->
    rrs_rf_prepare asl; rrs_ra_facts (); rrs_ra_final ()));;
