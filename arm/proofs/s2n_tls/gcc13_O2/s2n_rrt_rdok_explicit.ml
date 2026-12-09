(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the parts of the invariant   *)
(* that read the fields of the stuffers, at the state after a call that      *)
(* succeeds with a complete record (S2N_RRT_RDOK), as instances of the       *)
(* lemmas of s2n_rrt_ok_lemmas.ml: the new values of the fields from the     *)
(* postcondition of the callee and the facts of the stages, the case of the  *)
(* block of buffer_in (the callee allocated it or it was there), the offset  *)
(* 5 of the fragment from the premises of S2N_RRT_OK_EXTRA, and the fields   *)
(* of the connection that the callee keeps from the blindness premise.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_stages.ml";;

(* a conjunction from facts (by the term of each conjunct), special for    *)
(* the others                                                              *)

let rec rrt_ok_conj (facts:thm list) (special:term -> thm) (w:term) : thm =
  if is_conj w then
    CONJ (rrt_ok_conj facts special (lhand w))
         (rrt_ok_conj facts special (rand w))
  else
    try find (fun th -> aconv (concl th) w) facts with Failure _ -> special w;;

let S2N_RRT_ZX16 = prove
 (`!x:int16. word_zx x:int32 = word (val x)`,
  REWRITE_TAC[word_zx]);;

let rrt_ok_premise_th () : thm =
  MP (SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
        (rrs_bh_connk_of rrt_ok_flags)) (rrt_rf_th "kept");;

(* the facts that the lemmas of the explicit parts (shape, blobs, buffers,  *)
(* position) ask of the state after the call: the new values of the fields  *)
(* and the case of the block of buffer_in, for the record data d (rc0 and   *)
(* wcf: the read cursor 0 and the write cursor of the stuffer in)           *)

let rrt_ok_explicit_facts (bz:bool) (d:term) (rc0:thm) (wcf:thm) : thm list =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let tot5 = rrt_rf_th "tot5" in
  let zx = REWRITE_RULE [] S2N_RRT_ZX16 in
  let f1708 = rrt_pq_prove
    [("a",n "read (memory :> bytes8 (word_add conn (word 1708))) s' = \
             word_or bfl (word 4)"); ("b",eqv "bfl")]
    rrt_ok_f1708 (ASM_REWRITE_TAC[]) in
  let f1700 = rrt_pq_prove
    [("a",n "read (memory :> bytes32 (word_add conn (word 1700))) s' = \
             word (off + (val hwc + ucnt + m) - 5)"); ("t",tot5)]
    (rrt_parse "read (memory :> bytes32 (word_add conn (word 1700))) s' = \
                word (off + val len)")
    (ASM_REWRITE_TAC[tot5; ARITH_RULE `(5 + (a:num)) - 5 = a`]) in
  let f1720 = rrt_pq_prove
    [("a",n "read (memory :> bytes32 (word_add conn (word 1720))) s' = \
             word_zx len")]
    (rrt_parse "read (memory :> bytes32 (word_add conn (word 1720))) s' = \
                word (val len)")
    (ASM_REWRITE_TAC[zx]) in
  let f1744 = rrt_pq_prove
    [("a",n "read (memory :> bytes32 (word_add conn (word 1744))) s' = \
             word_zx len")]
    (rrt_parse "read (memory :> bytes32 (word_add conn (word 1744))) s' = \
                word (val len)")
    (ASM_REWRITE_TAC[zx]) in
  let ph0' = rrt_pq_flatc
    (REWRITE_RULE [if bz then EQT_INTRO (n "bdata = word 0")
                   else EQF_INTRO (n "~(bdata = word 0)")]
                  (rrt_rf_get rrt_ph0)) in
  let bd_eq = rrt_rf_eqv "bd" in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let f1712 = rrt_pq_prove
    [("a",n "read (memory :> bytes64 (word_add conn (word 1712))) s' = \
             word_add bd (word off)"); ("bd",bd_eq); ("case",case);
     ("p",el (if bz then 2 else 1) ph0')]
    (rrt_parse "read (memory :> bytes64 (word_add conn (word 1712))) s' = \
                word_add (read (memory :> bytes64 (word_add conn \
                  (word 1672))) s') (word off)")
    (ASM_REWRITE_TAC[]) in
  let news = [n "read (memory :> bytes32 (word_add conn (word 1656))) s' = \
                 word 0";
              n "read (memory :> bytes32 (word_add conn (word 1660))) s' = \
                 word 5";
              n "read (memory :> bytes32 (word_add conn (word 1664))) s' = \
                 word 5";
              n "read (memory :> bytes32 (word_add conn (word 1696))) s' = \
                 word (off + val len)";
              f1700;
              n "read (memory :> bytes32 (word_add conn (word 1704))) s' = \
                 word hF";
              f1712; f1720;
              n "read (memory :> bytes32 (word_add conn (word 1724))) s' = \
                 word 0";
              n "~bit 0 (read (memory :> bytes8 (word_add conn (word 1728))) \
                 s')";
              rc0; wcf; f1744;
              n "read (memory :> bytes8 (word_add conn (word 1748))) s' = \
                 word 4";
              n "read (memory :> bytes32 (word_add conn (word 1792))) s' = \
                 word 1"] in
  f1708 :: news;;

(* the bytes of the stuffer in at the state before: no data pointer when   *)
(* buffer_in has no block                                                  *)

let rrt_ok_in_null () : thm =
  let n x = rrt_rf_gets x in
  let bufs = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_int_bufs" th)
                      !rrt_rf_asl) in
  let bl = rrt_pq_flatc (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
             (REWRITE_RULE [s2n_int_bufs; LET_DEF; LET_END_DEF;
                            S2N_RRT_WORD_NEST] bufs)) in
  let dis = find (fun th -> is_disj(concl th) &&
    can (find_term (fun t -> t = `1712`)) (concl th) &&
    can (find_term (fun t -> t = `1672`)) (concl th)) bl in
  let case = n "bdata = word 0" in
  let blk = MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
          ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ val len <= 16384")
             case in
  let bs0 = TRANS (SYM (rrt_rf_def "bsize")) (CONJUNCT1 blk) in
  let vbs0 = REWRITE_RULE [VAL_WORD_0]
               (AP_TERM `val:int32->num` bs0) in
  rrt_pq_prove [("d",dis); ("v",vbs0)]
    (rrt_parse "read (memory :> bytes64 (word_add conn (word 1712))) s = \
                word 0")
    (ASM_CASES_TAC (rrt_parse "read (memory :> bytes64 (word_add conn \
                    (word 1712))) s = word 0") THENL
      [ASM_REWRITE_TAC[];
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_ARITH_TAC]);;

(* the new values of the block of buffer_in: the case of the lemmas (the    *)
(* disjunction of the new block and of the old block)                       *)

let rrt_ok_caseab_th (bz:bool) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let ph0' = rrt_pq_flatc
    (REWRITE_RULE [if bz then EQT_INTRO case else EQF_INTRO case]
                  (rrt_rf_get rrt_ph0)) in
  let bdef = rrt_rf_def "bdata" and bszd = rrt_rf_def "bsize"
  and balld = rrt_rf_def "ball" in
  let goal = vsubst [(if bz then `pb:int64` else `word 0:int64`),`nd:int64`;
                     (if bz then `h1:H` else `h:H`),`h':H`]
               (vsubst [`val (len:int16)`,`n:num`] rrt_ok_caseab) in
  if bz then begin
    let blk = n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
                 ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ \
                 val len <= 16384" in
    let a1 = TRANS (SYM bdef) case in
    let blk' = MP blk case in
    let a2 = TRANS (SYM bszd) (CONJUNCT1 blk') in
    let a3 = TRANS (SYM balld) (CONJUNCT1 (CONJUNCT2 blk')) in
    let a4 = rrt_ok_in_null () in
    let a5 = rrt_rf_th "c5" in
    let nb = rrt_rf_th "nb" in
    let hf_le = REWRITE_RULE [rrt_rf_eqv "bsize1"; EQT_INTRO case;
                              COND_CLAUSES; rrs_val16384]
                  (n "hF <= val bsize1") in
    let conj = end_itlist CONJ
      [a1; a2; a3; a4; a5; el 2 ph0'; el 3 ph0'; el 4 ph0'; el 5 ph0';
       rrt_rf_th "mem_pb"; CONJUNCT1 nb; hf_le] in
    rrt_pq_prove [("c",conj)] goal (DISJ1_TAC THEN ASM_REWRITE_TAC[])
  end else begin
    let facts = rrt_pq_flatc (MP (n "~(bdata = word 0) ==> \
         MEM (bdata,val ball) (live2 h) /\\ val bsize <= val ball /\\ \
         val bdata + val bsize < 2 EXP 64 /\\ 5 <= val bsize /\\ \
         val len <= val bsize") case) in
    let hf_le = REWRITE_RULE [rrt_rf_eqv "bsize1"; EQF_INTRO case;
                              COND_CLAUSES; bszd]
                  (n "hF <= val bsize1") in
    let lt = REWRITE_RULE [bdef; bszd] (el 2 facts) in
    let nz = REWRITE_RULE [bdef] case in
    let sam x y = rrt_pq_prove [("a",x); ("b",y)]
      (mk_eq(lhs(concl x), rhs(concl y))) (ASM_REWRITE_TAC[]) in
    ignore sam;
    let e1672 = TRANS (el 1 ph0') (rrt_rf_def "bdata") in
    let e1680 = TRANS (el 2 ph0') (rrt_rf_def "bsize") in
    let e1684 = TRANS (el 3 ph0') (rrt_rf_def "ball") in
    let e1688 = TRANS (el 4 ph0') (rrt_rf_def "bg") in
    let conj = end_itlist CONJ [e1672; e1680; e1684; e1688; hf_le; lt; nz] in
    rrt_pq_prove [("c",conj)] goal (DISJ2_TAC THEN ASM_REWRITE_TAC[])
  end;;

(* the fragment starts at the offset 5: the offsets of the callee and the   *)
(* extra premises (room, and the rewound view of in at 5)                   *)

let rrt_ok_off5 () : thm =
  let n x = rrt_rf_gets x in
  let x4a = rrt_rf_th "x4a" and x4b = rrt_rf_th "x4b" in
  let has c t = can (find_term (fun u -> u = c)) t in
  let imps = map snd (filter (fun (_,th) ->
    is_imp(concl th) && has `off:num` (concl th) &&
    has `bsize1:int32` (concl th) && not (has `hF:num` (concl th)))
    !rrt_rf_asl) in
  let lo = find (fun th -> lhand(concl th) = `val (hwc:int32) < 5`) imps in
  let hi = find (fun th -> lhand(concl th) = `val (hwc:int32) = 5`) imps in
  let le5 = rrt_pq_prove
    [("a",n "val hwc <= val hhwm"); ("b",n "val hhwm <= 5")]
    (rrt_parse "val hwc <= 5") ASM_ARITH_TAC in
  rrt_pq_prove
    [("lo",lo); ("hi",hi); ("x4a",x4a); ("x4b",x4b); ("le5",le5)]
    (rrt_parse "off = 5")
    (ASM_CASES_TAC `val (hwc:int32) < 5` THENL
      [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `val (hwc:int32) < 5`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
       SUBGOAL_THEN `val (hwc:int32) = 5` ASSUME_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `val (hwc:int32) = 5`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]]);;

(* the lemmas of the explicit parts at the state after (shape, blobs, the   *)
(* buffers, the position): d the record data, rc0 and wcf the facts of the  *)
(* read cursor and the write cursor of in, wle the fact LENGTH d <= val len *)
(* and lenle the bound of val len                                           *)

let rrt_ok_explicit (bz:bool) (d:term) (rc0:thm) (wcf:thm) (wle:thm)
                    (lenle:thm) : thm list =
  let n x = rrt_rf_gets x in
  let hp = if bz then `h1:H` else `h:H` in
  let nd = if bz then `pb:int64` else `word 0:int64` in
  let facts = rrt_ok_explicit_facts bz d rc0 wcf in
  let caseab = rrt_ok_caseab_th bz in
  let off5 = rrt_ok_off5 () in
  let tot5 = rrt_rf_th "tot5" in
  let off_hf = rrt_pq_prove
    [("a",n "off + (val hwc + ucnt + m) - 5 <= hF"); ("t",tot5)]
    (rrt_parse "off + val len <= hF")
    ASM_ARITH_TAC in
  let arith1 = CONJ off5 (CONJ wle (CONJ off_hf lenle)) in
  let shape_fs = rrt_pq_flatc (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE [s2n_int_shape; LET_DEF; LET_END_DEF; ALL; S2N_RRT_WORD_NEST]
       (n "s2n_int_shape conn s"))) in
  let arith2 = find (fun th -> concl th =
    `read (memory :> bytes32 (word_add (conn:int64) (word 1640)))
       (s:armstate) = word 5`) shape_fs in
  let prem = rrt_ok_premise_th () in
  let args = [`conn:int64`; `s:armstate`; `s':armstate`; nd;
              `live:H->(int64#num)list`; hp; `off:num`; `val (len:int16)`;
              mk_comb(`LENGTH:byte list->num`,d); `hF:num`] in
  let mk lem part =
    let inst = SPECL args lem in
    let ths = [prem; el 0 facts; caseab] @ tl facts @ [arith1; arith2; part] in
    (try ignore(MP inst (end_itlist CONJ ths)) with Failure _ ->
      let rec cmp (a:term) (b:term) : unit =
        if aconv a b then () else
        if is_conj a && is_conj b then (cmp (lhand a) (lhand b);
                                         cmp (rand a) (rand b))
        else Printf.printf "MISMATCH:\n want %s\n have %s\n%!"
               (string_of_term a) (string_of_term b) in
      cmp (lhand (concl inst)) (concl (end_itlist CONJ ths)));
    MP inst (end_itlist CONJ ths) in
  let mono lem x =
    if bz then
      MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`; `h1:H`;
                 `s:armstate`] lem) (CONJ (rrt_rf_th "live_mono") x)
    else x in
  let shape_s = n "s2n_int_shape conn s"
  and blobs_s = mono S2N_RRT_BLOBS_MONO (n "s2n_int_blobs conn live h s")
  and bufs_s = mono S2N_RRT_BUFS_MONO (n "s2n_int_bufs conn live h s")
  and pos_s = n "s2n_srv_pos_ok conn s" in
  [mk S2N_RRT_SHAPEO shape_s; mk S2N_RRT_BLOBSO blobs_s;
   mk S2N_RRT_BUFSO bufs_s; mk S2N_RRT_POSOKO pos_s];;
