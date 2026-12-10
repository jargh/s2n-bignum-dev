(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ         *)
(* DRIVER: fewer than five bytes of the record header, the callback blocked  *)
(* (S2N_RRS_RDF_N5B of s2n_rrs_rdf_n5_spec.ml).                              *)
(*                                                                           *)
(* The outcome is the blocked one of s2n_rio_rdf, with the ghost state of    *)
(* the m bytes read (s2n_rio_gf g m) and the heap of the callee: the machine *)
(* waits (S2N_RRS_STEP_BLOCKED: the input is exhausted when the callback is  *)
(* fair) and the head invariant holds at the state after the call            *)
(* (S2N_RRS_HEAD5 of s2n_rrs_head5_proof.ml) from the head invariant at the  *)
(* entry and the facts of the postcondition of the callee: the new values of *)
(* the cursors, of the blob of buffer_in and of the counter wire_bytes_in,   *)
(* the pieces of the connection that it keeps and the agreement of the       *)
(* bytes outside the written regions.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_n5_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_head5_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_ih.ml";;

(* the case of the blob of buffer_in (the disjunction of the lemma) *)

let rrs_n5b_case (bz:bool) (hp:term) : thm =
  let n x = rrs_rf_gets x in
  let eqv x = rrs_rf_eqv x in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let bdef = rrs_rf_def "bdata" in
  let ph0' = rrs_pq_flatc
    (REWRITE_RULE [if bz then EQT_INTRO case else EQF_INTRO case]
                  (rrs_rf_get rrs_ph0)) in
  let rd_defs = REWRITE_RULE [bdef; eqv "bsize"; eqv "ball"; eqv "bg"] in
  let hq_le = REWRITE_RULE
    [eqv "bsize1"; if bz then EQT_INTRO case else EQF_INTRO case;
     rrs_val16384; COND_CLAUSES] (n "hq <= val bsize1") in
  let goal = vsubst [`pb:int64`,`nd:int64`; hp,`h':H`] rrs_h5_caseab in
  if bz then begin
    let c1 = REWRITE_RULE [bdef] case in
    let a94c = rrs_pq_flatc
      (MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
              ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5") case) in
    let c2 = rd_defs (el 0 a94c) and c3 = rd_defs (el 1 a94c) in
    let c4 = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                        `s:armstate`] S2N_RRS_IND0)
                (end_itlist CONJ [n "s2n_int_bufs conn live h s"; c1; c2]) in
    let c5 = rrs_pq_prove [("a",n "~(bdata = word 0 /\\ pb = word 0)");
                           ("b",case)] `~(pb:int64 = word 0)`
             (ASM_MESON_TAC[]) in
    (* the new block: not wrapping, apart from the live blocks of h *)
    let hr = rrs_rf_th "hrepr" in
    let nb = MP (SPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `h1:H`; `pb:int64`; `conn:int64`; `cfgp:int64`; `p:int64`]
        S2N_RRS_NEWBLOCK)
      (end_itlist CONJ
        [el 3 (rrs_pq_flatc (rrs_rf_th "envf")); hr;
         n "s2n_hsee_carves_ok [conn,4280; cfgp,552; p,952]";
         MATCH_MP S2N_RRS_ZERO_APART
           (el 1 (rrs_pq_flatc (rrs_rf_th "envf")));
         el 4 (rrs_pq_flatc (rrs_rf_th "envf"));
         rrs_rf_th "mem_conn"; rrs_rf_th "mem_cfgp"; rrs_rf_th "mem_p";
         REWRITE_RULE [eqv "regions2"; eqv "heap_repr2"; eqv "live2"]
           (n "allocator_model regions2 align heap_repr2 live2 alloc free");
         n "alloc h 16384 = pb,h1"; c5]) in
    let mem_pb = rrs_pq_prove [("e",REWRITE_RULE [eqv "live2"] (el 1 ph0'))]
      `MEM (pb:int64,16384) ((live:H->(int64#num)list) (h1:H))`
      (SUBGOAL_THEN `MEM (pb:int64,16384) (s2n_hsee_carves_live
          (live:H->(int64#num)list) [conn:int64,4280; cfgp:int64,552;
          p:int64,952] (h1:H))` MP_TAC THENL
        [ASM_REWRITE_TAC[MEM]; REWRITE_TAC[S2N_HSEE_CARVES_LIVE] THEN
         MESON_TAC[]]) in
    let disj1 = end_itlist CONJ
      [c1; c2; c3; c4; c5; el 2 ph0'; el 3 ph0'; el 4 ph0'; el 5 ph0';
       mem_pb; CONJUNCT1 nb; hq_le; CONJUNCT2 nb] in
    rrs_pq_prove [("d",disj1)] goal
      (DISJ1_TAC THEN ASM_REWRITE_TAC[])
  end else begin
    let s'eq = map rd_defs (map (fun i -> el i ph0') [1;2;3;4]) in
    let disj2 = end_itlist CONJ (s'eq @ [rd_defs hq_le]) in
    rrs_pq_prove [("d",disj2)] goal
      (DISJ2_TAC THEN ASM_REWRITE_TAC[])
  end;;

(* D1b-xiv (s2n_srv_in_rel): while the header is incomplete the read cursor  *)
(* of buffer_in is the write cursor of header_in, so that the new cursor w   *)
(* of buffer_in (the callee: w = bwc + m) is the new count of the bytes of  *)
(* the header                                                                *)

let rrs_n5b_weq () : thm =
  let n x = rrs_rf_gets x in
  let eqv x = rrs_rf_eqv x in
  let head = rrs_rf_get (rrs_h5_head "h" "g" "s") in
  let hpts = rrs_pq_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT))) head) in
  let find_pt name = find (fun th -> rrs_rf_is_app name th) hpts in
  let rev_eqs = map (fun x -> SYM (eqv x)) ["hwc"; "brc"; "bwc"] in
  let g th = REWRITE_RULE rev_eqs th in
  let inrel = rrs_pq_flatc
    (g (CONV_RULE (rrs_bh_pred_conv [s2n_srv_in_rel])
                  (find_pt "s2n_srv_in_rel"))) in
  let bufs = rrs_pq_flatc
    (g (CONV_RULE (rrs_bh_pred_conv [s2n_int_bufs; s2n_int_stuffer; ALL])
                  (find_pt "s2n_int_bufs"))) in
  let pick tm l = find (fun th -> aconv (concl th) tm) l in
  let i4 = pick (rrs_parse "val hwc < 5 ==> val brc = val hwc") inrel in
  let le = pick (rrs_parse "val brc <= val bwc") bufs in
  rrs_pq_prove
    [("w",n "w = val bwc + m");
     ("c5",n "val hwc + val bwc - val brc + m < 5"); ("i4",i4); ("b",le)]
    (rrs_parse "w = val hwc + val bwc - val brc + m")
    (SUBGOAL_THEN `val (hwc:int32) < 5` ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `val (brc:int32) = val (hwc:int32)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
     ASM_ARITH_TAC);;

(* the facts and the arguments of the instances of the lemmas of the head   *)
(* invariant at the state after the call                                    *)

let rrs_n5b_hfacts (bz:bool) (hp:term) : thm list * term list =
  let n x = rrs_rf_gets x in
  let eqv x = rrs_rf_eqv x in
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
  let hb_ub = CONJUNCT1(CONJUNCT2 pend_th) in
  let pend_post = rrs_pq_prove
    [("a",REWRITE_RULE [eqv "inp"; eqv "st";
       n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g"]
       (n "read (memory :> bytelist (word_add conn (word 1624),\
           val hwc + val bwc - val brc + m)) s' = \
           APPEND hb (APPEND ub (SUB_LIST (0,m) (inp st)))"));
     ("b",hb_ub)]
    (rrs_parse "read (memory :> bytelist (word_add conn (word 1624),\
        val hwc + val bwc - val brc + m)) s' = \
        APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))")
    (ASM_REWRITE_TAC[APPEND_ASSOC]) in
  let wb = REWRITE_RULE [eqv "wb"]
    (n "read (memory :> bytes64 (word_add conn (word 2096))) s' = \
        word_add wb (word m)") in
  let f1708 = TRANS
    (n "read (memory :> bytes8 (word_add conn (word 1708))) s' = bfl")
    (eqv "bfl") in
  let hwc_le = rrs_pq_prove [("d",eqv "hwc")]
    (rrs_parse "val (read (memory :> bytes32 (word_add conn (word 1660))) s) \
                <= val hwc + val bwc - val brc + m")
    (REWRITE_TAC[eqv "hwc"] THEN ARITH_TAC) in
  let inp_tie = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                       SUB_LIST (m,LENGTH (inp st) - m) (inp st)") in
  let out_post =
    rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
  let hp_facts =
    [rrs_rf_th "hy"; rrs_rf_get (rrs_h5_head "h" "g" "s");
     rrs_rf_th "hrepr"; rrs_rf_th "live_mono";
     n "tls_srv_reads P cfg g"; m_le; le5;
     rrs_n5b_agr (); rrs_n5b_premise (); f1708; rrs_n5b_case bz hp;
     hwc_le; pend_post; wb; inp_tie; out_post; rrs_n5b_weq ()] in
  let args = s2n_rio_vars @ [hp; `s:armstate`; `s':armstate`; `m:num`;
    `pb:int64`; rrs_parse "val hwc + val bwc - val brc + m"; `hh:num`;
    `w:num`; `hq:num`] in
  (hp_facts,args);;

(* the head invariant at the state after the call *)

let rrs_n5b_head (bz:bool) (hp:term) : thm =
  let (facts,args) = rrs_n5b_hfacts bz hp in
  rrs_h5_instance S2N_RRS_HEAD5 args facts;;

(* the blocked outcome *)

let rrs_n5b_final (bz:bool) : tactic =
  W(fun (asl,w) ->
    rrs_rf_prepare asl;
    let hp = rrs_n5_facts bz in
    let n x = rrs_rf_gets x in
    let eqv x = rrs_rf_eqv x in
    let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrs_rf_f) in
    let head = rrs_n5b_head bz hp in
    let blk = rrs_rf_get rrs_n5_blk in
    let eloc = MP (n "read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
                      word 201326592 ==> read (memory :> bytes32 eloc) s' = \
                      word 11") blk in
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
    let le5 = rrs_pq_prove [("a",CONJUNCT2(CONJUNCT2 pend_th)); ("b",c5)]
      (rrs_parse "LENGTH (tls_g_rest g) + m < 5") ASM_ARITH_TAC in
    let inp_tie = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                         SUB_LIST (m,LENGTH (inp st) - m) (inp st)") in
    let fair = rrs_pq_prove
      [("a",rw (REWRITE_RULE [eqv "fair"]
           (n "fair /\\ read (memory :> bytes32 (word_add tlsb (word 32))) \
               s' = word 201326592 ==> \
               inp (read (memory :> bytes (io,iol)) s') = []")));
       ("b",blk); ("c",inp_tie)]
      (rrs_parse "fair_r ==> SUB_LIST (m,LENGTH (tls_g_inp g) - m) \
                  (tls_g_inp g) = []") (ASM_MESON_TAC[]) in
    let step_blocked =
      MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
                 `g:tls_ghost`; `m:num`] S2N_RRS_STEP_BLOCKED)
         (end_itlist CONJ
            [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
             n "tls_g_S g = tls_g_wire P g"; m_le; le5; fair]) in
    let kn = rrs_rf_kn () in
    let env = rrs_rf_pick "s2n_srv_env" kn in
    let a29 = inp_tie
    and a30 = rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
    EXISTS_TAC `s2n_rio_gf (g:tls_ghost) m` THEN EXISTS_TAC hp THEN
    REWRITE_TAC[s2n_rio_rdf] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC (CONJUNCT1 (rrs_rf_th "carved_repr"));
      ACCEPT_TAC (CONJUNCT1 (rrs_rf_th "mem_hp"));
      ACCEPT_TAC env;
      REWRITE_TAC (a29 :: gfs);
      REWRITE_TAC (a30 :: gfs);
      DISJ1_TAC THEN REPEAT CONJ_TAC THEN
      FIRST (map ACCEPT_TAC ([blk; eloc; step_blocked; head] @ gfs))]);;

let rrs_n5b_branch (bz:bool) : tactic = rrs_n5b_final bz;;

let S2N_RRS_RDF_N5B = prove(S2N_RRS_RDF_N5B_STMT,
  rrs_rf_setup_tac THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hh:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      rrs_pq_has_const "read" (concl th) &&
      can (find_term (fun t -> t = `1664`)) (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hq:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      can (find_term (fun t -> t = `1704`)) (concl th))) THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrs_n5b_branch true; rrs_n5b_branch false]);;
