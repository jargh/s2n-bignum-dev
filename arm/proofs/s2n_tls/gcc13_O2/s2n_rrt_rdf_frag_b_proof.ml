(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the header of the record is  *)
(* complete, the fragment is not, and the callback blocked (S2N_RRT_RDF_     *)
(* FRAG_B of s2n_rrt_outcomes_spec.ml).                                      *)
(*                                                                           *)
(* The outcome is the blocked one of s2n_rio_rdf, with the ghost state of    *)
(* the m bytes read (s2n_rio_gf g m) and the heap of the callee (h1 if the   *)
(* callee allocated the block of buffer_in, h otherwise): the machine waits  *)
(* (S2N_RRT_STEP_BLOCKED_G: the bytes read are not yet a record, the input   *)
(* is exhausted when the callback is fair) and the head invariant holds at   *)
(* the state after the call. Its parts are                                   *)
(*  - the abstract ones, for the ghost state s2n_rio_gf g m (the bytes read  *)
(*    are an incomplete record: S2N_RRT_GF_INV_FRAG);                        *)
(*  - Kn, Ka and Kr from the blindness lemma for the frame of the callee     *)
(*    (the instance in the table) and Kx from the lemma for the owned blocks *)
(*    (the stored hello, the heap part, the contents of handshake.io) with   *)
(*    the count of the bytes read;                                           *)
(*  - the pending bytes: the five bytes of the header of header_in and the   *)
(*    bytes of the fragment in the view `in` of buffer_in (S2N_RRT_PENDG);   *)
(*  - the cursors and the blobs of the stuffers: the parts that read them    *)
(*    are the instances of the generic lemmas S2N_RRT_BUFSG, S2N_RRT_INRELG, *)
(*    S2N_RRT_SHAPEG and S2N_RRT_BLOBSG (the fragment starts at the offset 5 *)
(*    of the block of buffer_in), the position and the status are kept.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_hdr_head.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_fail_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_frag_lemmas.ml";;

(* the facts of the case: the heap, the carved model, the ghost state and   *)
(* the blindness instance of the frame (20 pieces of the connection kept),  *)
(* the extra facts and the conditions of the open stage that the heap parts *)
(* use                                                                      *)

let rrt_fb_prefix (bz:bool) : term =
  let hp = rrt_hf_facts bz in
  let kept14 = rrt_rf_th "kept" in
  rrt_rf_put "kept"
    (rrt_pq_prove [("k",kept14)] (rrt_bn_kept_tm rrs_conn_pieces)
       (UNDISCH_TAC (concl kept14) THEN REWRITE_TAC[ALL] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[]));
  rrt_ok_extra ();
  rrt_ok_stage_c ();
  ignore(rrt_ok_kx_f2 bz);
  hp;;

let rrt_fb_bufs_fields =
  [1632,64; 1640,32; 1668,8; 1752,64; 1760,32; 1776,32; 1780,32; 1784,32;
   1788,8; 1816,64; 1824,32; 1840,32; 1844,32; 1848,32; 1852,8; 1872,64;
   1880,32; 1896,32; 1900,32; 1904,32; 1908,8];;

(* the bytes of the stuffer buffer_in as the heap parts take them, and the *)
(* values of the fields of the call that the lemmas need                   *)

let rrt_fb_vals (bz:bool) =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let sc = if bz then EQT_INTRO case else EQF_INTRO case in
  let ph0 = rrt_pq_flatc (REWRITE_RULE [sc] (rrt_rf_get rrt_ph0)) in
  let ph = if bz then (fun i -> el (i+1) ph0) else (fun i -> el i ph0) in
  let b1672 = ph 1 and b1680 = ph 2 in
  let rd k bits st = rrt_fc_rd bits k st in
  let a1696 = n "read (memory :> bytes32 (word_add conn (word 1696))) s' = \
                 word (off + (val hwc + ucnt + m) - 5)"
  and a1740 = n "read (memory :> bytes32 (word_add conn (word 1740))) s' = \
                 word ((val hwc + ucnt + m) - 5)" in
  (b1672,b1680,a1696,a1740);;


(* the offset of the fragment is 5 (the exit class X11 and the invariant:    *)
(* S2N_RRT_OK_EXTRA) *)

let rrt_fb_off5 (bz:bool) (hp:term) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let feq = rrt_fc_feq_prem () in
  let (b1672,b1680,a1696,a1740) = rrt_fb_vals bz in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let sc = if bz then EQT_INTRO case else EQF_INTRO case in
  let bd_d = REWRITE_RULE [sc; COND_CLAUSES] (eqv "bd") in
  let bs1_d = REWRITE_RULE [sc; COND_CLAUSES] (eqv "bsize1") in
  let (fits,bnd,nz) = rrt_fc_room bz in
  let kx = rand(rhs(concl a1696)) and kk = rand(rhs(concl a1740)) in
  let bdv = if bz then `pb:int64` else `bdata:int64` in
  let bsv = if bz then `word 16384:int32` else `bsize:int32` in
  let idv = `word_add (bd:int64) (word (off:num)):int64` in
  let isv = `word_zx (len:int16):int32` in
  let bflv = `word_or (bfl:byte) (word 4):byte` in
  (* the facts of the exists hq *)
  let hq_a = n "off + (val hwc + ucnt + m) - 5 <= hq" in
  let hq_b = n "hq <= val bsize1" in
  (* the offset of the fragment is 5 *)
  let off5 = rrt_pq_prove
    [("o1",n "val hwc < 5 ==> (5 + val len <= val bsize1 ==> off = 5) /\\ \
                              (~(5 + val len <= val bsize1) ==> off = 0)");
     ("o2",n "val hwc = 5 ==> (val brc - (val iw - val ir) + val len <= \
                              val bsize1 ==> off = val brc - (val iw - \
                              val ir)) /\\ \
                             (~(val brc - (val iw - val ir) + val len <= \
                                val bsize1) ==> off = 0)");
     ("a",rrt_rf_th "x4a"); ("b",rrt_rf_th "x4b");
     ("le",n "val hwc <= val hhwm"); ("le5",n "val hhwm <= 5")]
    (rrt_parse "off = 5")
    (ASM_CASES_TAC `val (hwc:int32) < 5` THENL
      [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `val (hwc:int32) < 5`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
       SUBGOAL_THEN `val (hwc:int32) = 5` ASSUME_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `val (hwc:int32) = 5`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       FIRST_X_ASSUM(fun th -> if concl th = `val (hwc:int32) = 5 ==>
           val (brc:int32) - (val (iw:int32) - val (ir:int32)) = 5`
         then MP_TAC th else NO_TAC) THEN
       ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_MESON_TAC[]]) in
  rrt_rf_put "off5" off5;
  off5;;

(* the instance of S2N_RRT_BUFSG at the state after the call *)
let rrt_fb_bufs_inst (bz:bool) (hp:term) (bufs_s:thm) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let feq = rrt_fc_feq_prem () in
  let (b1672,b1680,a1696,a1740) = rrt_fb_vals bz in
  let off5 = rrt_rf_th "off5" in
  let case = n (if bz then "bdata = word 0" else "~(bdata = word 0)") in
  let sc = if bz then EQT_INTRO case else EQF_INTRO case in
  let bd_d = REWRITE_RULE [sc; COND_CLAUSES] (eqv "bd") in
  let bs1_d = REWRITE_RULE [sc; COND_CLAUSES] (eqv "bsize1") in
  let (fits,bnd,nz) = rrt_fc_room bz in
  let kx = rand(rhs(concl a1696)) and kk = rand(rhs(concl a1740)) in
  let bdv = if bz then `pb:int64` else `bdata:int64` in
  let bsv = if bz then `word 16384:int32` else `bsize:int32` in
  let idv = `word_add (bd:int64) (word (off:num)):int64` in
  let isv = `word_zx (len:int16):int32` in
  let bflv = `word_or (bfl:byte) (word 4):byte` in
  let iflv = `word 0:byte` in
  let hq_a = n "off + (val hwc + ucnt + m) - 5 <= hq" in
  let hq_b = n "hq <= val bsize1" in
  let c3 = rrt_rf_get rrt_c3 in
  let a1704 = n "read (memory :> bytes32 (word_add conn (word 1704))) s' = \
                 word hq" in
  let rd32 k = n (Printf.sprintf "read (memory :> bytes32 (word_add conn \
                 (word %d))) s' = word 0" k) in
  let a1656 = rd32 1656 and a1736 = rd32 1736 in
  let a1660 = n "read (memory :> bytes32 (word_add conn (word 1660))) s' = \
                 word 5"
  and a1664 = n "read (memory :> bytes32 (word_add conn (word 1664))) s' = \
                 word 5"
  and a1708 = n "read (memory :> bytes8 (word_add conn (word 1708))) s' = \
                 word_or bfl (word 4)"
  and a1712 = n "read (memory :> bytes64 (word_add conn (word 1712))) s' = \
                 word_add bd (word off)"
  and a1720 = n "read (memory :> bytes32 (word_add conn (word 1720))) s' = \
                 word_zx len"
  and a1700 = n "read (memory :> bytes32 (word_add conn (word 1700))) s' = \
                 word (off + (val hwc + ucnt + m) - 5)"
  and a1744 = n "read (memory :> bytes32 (word_add conn (word 1744))) s' = \
                 word ((val hwc + ucnt + m) - 5)"
  and a1748 = n "read (memory :> bytes8 (word_add conn (word 1748))) s' = \
                 word 0" in
  let kept_th = map (fun (k,bits) -> feq k bits) rrt_fb_bufs_fields in
  (* the instantiated conditions *)
  let args = [`bd:int64`,bdv; `bs:int32`,bsv; `bfl:byte`,bflv;
              `id:int64`,idv; `is:int32`,isv; `ifl:byte`,iflv;
              `hrc:num`,`0`; `hwc:num`,`5`; `hhm:num`,`5`;
              `brc:num`,kx; `bwc:num`,kx; `bhm:num`,`hq:num`;
              `irc:num`,`0`; `iwc:num`,kk; `ihm:num`,kk;
              `h':H`,hp] in
  let cond_tm = vsubst (map (fun (v,t) -> (t,v)) args) rrt_fl_bufs_cond in
  let conds = conjuncts cond_tm in
  (* the numeric facts *)
  let size5 = find (fun th -> aconv (concl th)
      `read (memory :> bytes32 (word_add (conn:int64) (word 1640)))
            (s:armstate) = word 5`)
    (rrt_fc_flat s2n_int_shape (n "s2n_int_shape conn s")) in
  let vsz5 = REWRITE_RULE [VAL_WORD; DIMINDEX_32]
    (AP_TERM `val:int32->num` size5) in
  let vbs1 = REWRITE_RULE [DIMINDEX_32] (ISPEC `bsize1:int32` VAL_BOUND) in
  let vlen = REWRITE_RULE [DIMINDEX_16] (ISPEC `len:int16` VAL_BOUND) in
  let vzx = SPEC `len:int16` S2N_RRT_VAL_ZX16 in
  let vbs = if bz then rrs_val16384 else TRUTH in
  let vbs1_eq = REWRITE_RULE [rrs_val16384]
    (AP_TERM `val:int32->num` bs1_d) in
  let arith_facts = [hq_a; hq_b; c3; vsz5; vbs1; vlen; vzx; bs1_d; fits;
                     off5; vbs; bd_d; vbs1_eq] in
  let prove_arith c = rrt_pq_prove (map (fun th -> ("a",th)) arith_facts) c
    (REWRITE_TAC[rrs_val16384; vzx; bs1_d; VAL_WORD_0] THEN
     CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC) in
  let rec take k l = if k = 0 then [] else hd l :: take (k-1) (tl l) in
  let ths = map prove_arith (take 18 conds) in
  let bl = rrt_pq_flatc (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE [s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF; LET_END_DEF;
                   S2N_RRT_WORD_NEST] bufs_s)) in
  let bfl_def = rrt_rf_def "bfl" in
  (* bit 0 of the flags of buffer_in: the blob is a live block *)
  let c18 =
    if bz then
      rrt_pq_prove [("m",rrt_rf_th "mem_pb")] (el 18 conds)
        (DISCH_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[rrs_val16384])
    else begin
      let imp18 = find (fun th -> is_imp(concl th) &&
        can (find_term (fun u -> u = `1672`)) (concl th) &&
        can (find_term (fun u -> u = `1708`)) (lhand(concl th))) bl in
      rrt_pq_prove
        ([("i",imp18); ("d",bfl_def); ("o",SPEC `bfl:byte` S2N_RRT_BIT0_OR4);
          ("bd",rrt_rf_def "bdata"); ("bs",rrt_rf_def "bsize")])
        (el 18 conds)
        (REWRITE_TAC[S2N_RRT_BIT0_OR4] THEN ASM_REWRITE_TAC[])
    end in
  let c19 = rrt_pq_prove [] (el 19 conds)
    (REWRITE_TAC[S2N_RRT_NBIT0_0]) in
  let c20 = rrt_pq_prove
    (map (fun th -> ("a",th)) arith_facts)
    (el 20 conds)
    (DISJ2_TAC THEN CONJ_TAC THENL
      [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[vzx; rrs_val16384] THEN
                          ASM_ARITH_TAC]) in
  let c21 =
    if bz then rrt_pq_prove [] (el 21 conds)
        (DISCH_TAC THEN REWRITE_TAC[rrs_val16384])
    else begin
      let imp21 = find (fun th -> is_imp(concl th) &&
        can (find_term (fun u -> u = `16384`)) (concl th) &&
        can (find_term (fun u -> u = `1672`)) (lhand(concl th))) bl in
      rrt_pq_prove [("i",imp21); ("bd",rrt_rf_def "bdata");
                    ("bs",rrt_rf_def "bsize")] (el 21 conds)
        (ASM_REWRITE_TAC[])
    end in
  let c22 = rrt_rf_th "live_mono" in
  let conds_th = ths @ [c18; c19; c20; c21; c22] in
  let facts = kept_th @ [a1656; a1660; a1664; b1672; b1680; a1700; a1704;
                         a1708; a1712; a1720; a1736; a1744; a1748;
                         a1696; a1740] @ conds_th @ [bufs_s] in
  rrt_fl_apply S2N_RRT_BUFSG
    [`conn:int64`; `live:H->(int64#num)list`; `h:H`; hp; `s:armstate`;
     `s':armstate`; bdv; bsv; bflv; idv; isv; iflv; `0`; `5`; `5`; kx; kx;
     `hq:num`; `0`; kk; kk]
    facts;;
let rrt_fb_eq (nm:string) (iff:thm) (th:thm) : thm =
  try EQ_MP iff th with Failure m ->
    (let w = conjuncts (lhs (concl iff)) and g = conjuncts (concl th) in
     Printf.printf "FBEQ %s: %d wanted, %d given\n%!" nm (length w) (length g);
     List.iteri (fun i c ->
       let ok = try aconv c (el i g) with Failure _ -> false in
       if not ok then begin
         Printf.printf "FBEQ %s: conjunct %d differs\nWANT: %s\nGOT: %s\n%!"
           nm i (string_of_term c)
           (try string_of_term (el i g) with Failure _ -> "none") end) w;
     failwith m);;


(* ------------------------------------------------------------------------- *)
(* The header and the bytes read: the first five bytes of the bytes read are *)
(* the header that the callee stored in header_in, the rest are the bytes of *)
(* the fragment that it stored in the view `in`, and the bytes read are an   *)
(* incomplete record.                                                        *)
(* ------------------------------------------------------------------------- *)

let rrt_fb_hdr () : unit =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let m_le = rw (n "m <= LENGTH (inp st)") in
  let not_c1 = rrt_rf_get rrt_not_c1 in
  let c3 = rrt_rf_get rrt_c3 in
  let s8 = n "LENGTH (tls_g_rest g) = val hwc + ucnt" in
  let stream_eq = rrt_rf_stream_eq () in
  let ge5 = rrt_pq_prove [("a",s8); ("b",not_c1)]
    (rrt_parse "5 <= LENGTH (tls_g_rest g) + m") ASM_ARITH_TAC in
  let ge5s = rrt_pq_prove [("a",ge5); ("b",m_le)]
    (rrt_parse "5 <= LENGTH (APPEND (tls_g_rest g) (tls_g_inp g))")
    (REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC) in
  let ge5S = rrt_pq_prove [("a",ge5s); ("b",stream_eq)]
    (rrt_parse "5 <= LENGTH (APPEND hb (APPEND ub (inp st)))")
    (REWRITE_TAC[stream_eq] THEN ASM_REWRITE_TAC[]) in
  let len_val = rrt_rf_len_val stream_eq ge5s in
  let lenf = MP (SPECL [`tls_g_rest g`; `tls_g_inp g`; `m:num`]
                       S2N_RRT_LEN_FIELD) (CONJ m_le ge5) in
  let lm = MP (SPECL [`tls_g_inp g`; `m:num`] S2N_RRS_LENGTH_PREFIX) m_le in
  (* the bytes read are an incomplete record *)
  let incompl = rrt_pq_prove
    [("s8",s8); ("c3",c3); ("len",len_val); ("d",lenf); ("e",lm)]
    (rrt_parse "tls_rec_incomplete \
                (APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g)))")
    (REWRITE_TAC[tls_rec_incomplete; LENGTH_APPEND; lenf; GSYM len_val;
                 lm] THEN
     DISJ2_TAC THEN ASM_ARITH_TAC) in
  rrt_rf_put "fb_ge5" ge5; rrt_rf_put "fb_ge5s" ge5s;
  rrt_rf_put "fb_incompl" incompl;
  (* the bytes of the header are those of the stream *)
  let el_eq i = rrt_pq_prove
    [("a",stream_eq); ("c",ge5); ("e",m_le)]
    (rrt_parse (Printf.sprintf "EL %d (APPEND (tls_g_rest g) \
        (SUB_LIST (0,m) (tls_g_inp g))) = \
        EL %d (APPEND hb (APPEND ub (inp st)))" i i))
    (REWRITE_TAC[stream_eq] THEN MATCH_MP_TAC S2N_RRS_EL_PREFIX THEN
     ASM_ARITH_TAC) in
  let e0 = el_eq 0 and e1 = el_eq 1 and e2 = el_eq 2 and e3 = el_eq 3
  and e4 = el_eq 4 in
  let t_eq = rrt_pq_prove
    [("a",eqv "t"); ("b",ge5S); ("c",e0)]
    (rrt_parse "t = EL 0 (APPEND (tls_g_rest g) \
                         (SUB_LIST (0,m) (tls_g_inp g)))")
    (ASM_REWRITE_TAC[]) in
  let v_eq = rrt_pq_prove
    [("a",eqv "v"); ("b",ge5S); ("c",e1); ("d",e2)]
    (rrt_parse "v = word (tls_num [EL 1 (APPEND (tls_g_rest g) \
                         (SUB_LIST (0,m) (tls_g_inp g))); \
                         EL 2 (APPEND (tls_g_rest g) \
                         (SUB_LIST (0,m) (tls_g_inp g)))])")
    (ASM_REWRITE_TAC[]) in
  let len_eq = rrt_pq_prove
    [("a",eqv "len"); ("b",ge5S); ("c",e3); ("d",e4)]
    (rrt_parse "len = word (tls_num [EL 3 (APPEND (tls_g_rest g) \
                         (SUB_LIST (0,m) (tls_g_inp g))); \
                         EL 4 (APPEND (tls_g_rest g) \
                         (SUB_LIST (0,m) (tls_g_inp g)))])")
    (ASM_REWRITE_TAC[]) in
  let sp5 = rrt_pq_prove [("a",ge5); ("b",s8)]
    (rrt_parse "5 <= LENGTH (APPEND (tls_g_rest g) \
                              (SUB_LIST (0,m) (tls_g_inp g)))")
    (REWRITE_TAC[LENGTH_APPEND; lm] THEN ASM_ARITH_TAC) in
  let first5 = MP (SPEC `APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))`
                     S2N_RRT_FIRST5) sp5 in
  (* the bytes of the header in header_in, and the pending bytes *)
  let hdr = rrt_pq_prove [("t",t_eq); ("v",v_eq); ("l",len_eq); ("f",first5)]
    (rrt_parse "CONS t (APPEND (tls_u16 v) (tls_u16 len)) = \
                SUB_LIST (0,5) (APPEND (tls_g_rest g) \
                                (SUB_LIST (0,m) (tls_g_inp g)))")
    (ASM_REWRITE_TAC[S2N_RRT_U16_NUM; APPEND; CONS_11]) in
  rrt_rf_put "fb_hdr" hdr;
  ();;

(* the five bytes of a list and the rest *)

let S2N_RRT_SPLIT5 = prove
 (`!l:byte list. 5 <= LENGTH l
     ==> APPEND (SUB_LIST (0,5) l) (SUB_LIST (5,LENGTH l - 5) l) = l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:byte list`; `SUB_LIST (0,5) (l:byte list)`;
                 `SUB_LIST (5,LENGTH (l:byte list) - 5) l`; `5`]
                APPEND_EQ_SUB_LIST) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The head invariant at the state after the call.                           *)
(* ------------------------------------------------------------------------- *)

let rrt_fb_head (bz:bool) (hp:term) : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let feq = rrt_fc_feq_prem () in
  let g1 = `s2n_rio_gf (g:tls_ghost) m` in
  let gf = rrt_pq_flatc (SPECL [`g:tls_ghost`; `m:num`] S2N_RRS_GF_FIELDS) in
  (* the parts of the head invariant at the state before *)
  let head = rrt_rf_get (rrs_h5_head "h" "g" "s") in
  let hpts = rrt_pq_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT))) head) in
  let find_pt name = find (fun th -> rrt_rf_is_app name th) hpts in
  let find_eq name = find (fun th -> is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = name
     with Failure _ -> false)) hpts in
  let fl_nil = find_eq "tls_g_fl" and s_wire = find_eq "tls_g_S" in
  let inv_abs = find_pt "tls_inv_abs" in
  let reads = n "tls_srv_reads P cfg g" in
  let kk = find_pt "s2n_mp_K" in
  let kp = rrt_pq_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_RIO_K_SPLIT))) kk) in
  let kx_s = rrt_pq_flatc (REWRITE_RULE [s2n_rio_Kx] (el 3 kp)) in
  let misc_s = find (fun th -> rrt_rf_is_app "s2n_rio_misc_wb" th) kx_s in
  let bufs_s = find_pt "s2n_int_bufs" and posok_s = find_pt "s2n_srv_pos_ok"
  and status_s = find_pt "s2n_srv_in_status" in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let m_le = rw (n "m <= LENGTH (inp st)") in
  (* the heap parts, the offset and the stuffers *)
  let a4 = n "read (memory :> bytes8 (word_add conn (word 1748))) s' = \
              word 0" in
  let (shape',blobs',kxf) =
    rrt_fc_heap_parts bz hp a4 `word 0:byte` S2N_RRT_NBIT0_0 S2N_RRT_KX20
      feq in
  let off5 = rrt_fb_off5 bz hp in
  let bufs' = rrt_fb_bufs_inst bz hp bufs_s in
  rrt_fb_hdr ();
  let incompl = rrt_rf_th "fb_incompl" in
  (* the abstract part *)
  let inv' = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                        `m:num`] S2N_RRT_GF_INV_FRAG)
                (end_itlist CONJ [reads; inv_abs; s_wire; m_le; incompl]) in
  let rd' = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:num`]
                      S2N_RRS_GF_READS) reads in
  let wire' = rrt_pq_prove
    (map (fun t -> ("p",t)) (REWRITE_RULE [tls_g_wire] s_wire :: fl_nil :: gf))
    `tls_g_S (s2n_rio_gf (g:tls_ghost) m) =
     tls_g_wire (P:tls_prims) (s2n_rio_gf g m)`
    (REWRITE_TAC[tls_g_wire] THEN ASM_REWRITE_TAC[]) in
  (* the values of the cursors and the blob, for the lemmas of the parts *)
  let sc = if bz then EQT_INTRO (n "bdata = word 0")
           else EQF_INTRO (n "~(bdata = word 0)") in
  let bd_d = REWRITE_RULE [sc; COND_CLAUSES] (eqv "bd") in
  let (b1672,_,_,_) = rrt_fb_vals bz in
  let bdv = if bz then `pb:int64` else `bdata:int64` in
  let kv = rrt_parse "(val hwc + ucnt + m) - 5" in
  let a x = REWRITE_RULE [off5; bd_d] (n x) in
  let a1660 = n "read (memory :> bytes32 (word_add conn (word 1660))) s' = \
                 word 5"
  and a1696 = a "read (memory :> bytes32 (word_add conn (word 1696))) s' = \
                 word (off + (val hwc + ucnt + m) - 5)"
  and a1700 = a "read (memory :> bytes32 (word_add conn (word 1700))) s' = \
                 word (off + (val hwc + ucnt + m) - 5)"
  and a1712 = a "read (memory :> bytes64 (word_add conn (word 1712))) s' = \
                 word_add bd (word off)"
  and a1736 = n "read (memory :> bytes32 (word_add conn (word 1736))) s' = \
                 word 0"
  and a1740 = n "read (memory :> bytes32 (word_add conn (word 1740))) s' = \
                 word ((val hwc + ucnt + m) - 5)" in
  (* the side conditions *)
  let (fits,bnd,nz) = rrt_fc_room bz in
  let bs1_d = REWRITE_RULE [sc; COND_CLAUSES] (eqv "bsize1") in
  let vbs1 = REWRITE_RULE [DIMINDEX_32] (ISPEC `bsize1:int32` VAL_BOUND) in
  let hq_a = n "off + (val hwc + ucnt + m) - 5 <= hq"
  and hq_b = n "hq <= val bsize1" in
  let bd_ne0 =
    if bz then rrt_rf_th "c5" else n "~(bdata = word 0)" in
  let facts = [fits; bnd; hq_a; hq_b; vbs1; rrt_rf_th "fb_ge5"; off5;
               REWRITE_RULE [bd_d] bnd; rrt_rf_get rrt_c3;
               n "LENGTH (tls_g_rest g) = val hwc + ucnt"] in
  let nz64 = rrt_pq_prove (map (fun th -> ("a",th)) facts @ [("d",bd_d)])
    (mk_comb(mk_comb(`(<):num->num->bool`,
        mk_comb(mk_comb(`(+):num->num->num`,mk_comb(`val:int64->num`,bdv)),
                `5`)),`2 EXP 64`))
    (ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  let k32 = rrt_pq_prove (map (fun th -> ("a",th)) facts)
    (rrt_parse "5 + ((val hwc + ucnt + m) - 5) < 2 EXP 32")
    (ASM_ARITH_TAC) in
  (* the cursors and the blob of in: S2N_RRT_INRELG *)
  let inrel' = rrt_fl_apply S2N_RRT_INRELG
    [`conn:int64`; `s':armstate`; bdv; kv]
    [a1660; b1672; a1696; a1700; a1712; a1736; a1740; bd_ne0; nz64; k32] in
  (* the pending bytes: S2N_RRT_PENDG and the bytes of the stream *)
  let hdr = rrt_rf_th "fb_hdr" in
  let hdr_bytes = n "read (memory :> bytelist (word_add conn (word 1624),5)) \
                     s' = CONS t (APPEND (tls_u16 v) (tls_u16 len))" in
  let frag_bytes = a "read (memory :> bytelist (word_add bd (word off), \
                      (val hwc + ucnt + m) - 5)) s' = \
                      SUB_LIST (5,(val hwc + ucnt + m) - 5) \
                        (APPEND hb (APPEND ub (inp st)))" in
  let k32' = rrt_pq_prove (map (fun th -> ("a",th)) facts)
    (rrt_parse "(val hwc + ucnt + m) - 5 < 2 EXP 32") ASM_ARITH_TAC in
  let pend = rrt_fl_apply S2N_RRT_PENDG
    [`conn:int64`; `s':armstate`; bdv; kv;
     rrt_parse "CONS t (APPEND (tls_u16 v) (tls_u16 len))";
     rrt_parse "SUB_LIST (5,(val hwc + ucnt + m) - 5) \
                  (APPEND hb (APPEND ub (inp st)))"]
    [a1660; a1712; a1736; a1740; k32'; hdr_bytes; frag_bytes] in
  (* the pending bytes are those of the ghost state *)
  let s8 = n "LENGTH (tls_g_rest g) = val hwc + ucnt" in
  let stream_eq = rrt_rf_stream_eq () in
  let lm = MP (SPECL [`tls_g_inp g`; `m:num`] S2N_RRS_LENGTH_PREFIX) m_le in
  let sp' = rrt_parse "APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))" in
  let len_sp' = rrt_pq_prove [("s8",s8); ("lm",lm)]
    (mk_eq(mk_comb(`LENGTH:byte list->num`,sp'),
           rrt_parse "val hwc + ucnt + m"))
    (REWRITE_TAC[LENGTH_APPEND; lm; s8] THEN ARITH_TAC) in
  let ct_eq = rrt_pq_prove
    [("a",stream_eq); ("s8",s8); ("ge5",rrt_rf_th "fb_ge5")]
    (rrt_parse "SUB_LIST (5,(val hwc + ucnt + m) - 5) \
                  (APPEND hb (APPEND ub (inp st))) = \
                SUB_LIST (5,(val hwc + ucnt + m) - 5) \
                  (APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g)))")
    (REWRITE_TAC[stream_eq] THEN
     SUBGOAL_THEN
      `APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g)) =
       SUB_LIST (0,LENGTH (tls_g_rest g) + m)
                (APPEND (tls_g_rest g) (tls_g_inp g))` SUBST1_TAC THENL
      [REWRITE_TAC[S2N_RRT_PREFIX_STREAM]; ALL_TAC] THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_RRT_SUBLIST_PREFIX THEN
     ASM_ARITH_TAC) in
  let sp5 = rrt_pq_prove [("a",rrt_rf_th "fb_ge5"); ("l",len_sp'); ("s8",s8)]
    (mk_comb(mk_comb(`(<=):num->num->bool`,`5`),
             mk_comb(`LENGTH:byte list->num`,sp')))
    (ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  let split5 = REWRITE_RULE [len_sp'] (MP (SPEC sp' S2N_RRT_SPLIT5) sp5) in
  let pend_eq = rrt_pq_prove [("h",hdr); ("c",ct_eq); ("s",split5)]
    (mk_eq(rrt_parse "APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) \
        (SUB_LIST (5,(val hwc + ucnt + m) - 5) \
           (APPEND hb (APPEND ub (inp st))))",sp'))
    (REWRITE_TAC[hdr; ct_eq] THEN ASM_REWRITE_TAC[]) in
  let pending' = TRANS (TRANS pend pend_eq) (SYM (el 6 gf)) in
  (* the position and the status are kept (the status as the ghost isv) *)
  let posok' = MP (SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                         S2N_RRT_POSOKG)
    (end_itlist CONJ [feq 2060 32; feq 2032 32; posok_s]) in
  let a1792 = TRANS (n "read (memory :> bytes32 (word_add conn (word 1792))) \
                        s' = isv") (eqv "isv") in
  let status' = MP (SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                          S2N_RRT_STATUSG) (CONJ a1792 status_s) in
  (* Kx: the inputs, the stored hello, the count of the bytes read, the heap *)
  let a29 = rw (n "inp (read (memory :> bytes (io,iol)) s') = \
                   SUB_LIST (m,LENGTH (inp st) - m) (inp st)")
  and a30 = rw (n "outp (read (memory :> bytes (io,iol)) s') = outp st") in
  let inp' = rrt_pq_prove [("a",a29)]
    (rrt_parse "inpf (read (memory :> bytes (io,iol)) s') = \
                tls_g_inp (s2n_rio_gf g m)")
    (REWRITE_TAC (a29 :: gf)) in
  let out' = rrt_pq_prove [("a",a30)]
    (rrt_parse "outpf (read (memory :> bytes (io,iol)) s') = \
                tls_g_S (s2n_rio_gf g m)")
    (REWRITE_TAC (a30 :: gf)) in
  let wb = REWRITE_RULE [eqv "wb"]
    (n "read (memory :> bytes64 (word_add conn (word 2096))) s' = \
        word_add wb (word m)") in
  let misc' = MP (SPECL [`conn:int64`; `g:tls_ghost`; `m:num`; `s:armstate`;
                         `s':armstate`] S2N_RRS_MISC_WB5)
                 (end_itlist CONJ [misc_s; wb; m_le]) in
  let kx' = rrt_fb_eq "kx"
    (SYM (SPECL (rrs_h5_args s2n_rio_Kx hp g1 `s':armstate`) s2n_rio_Kx))
    (end_itlist CONJ [inp'; out'; el 0 kxf; misc'; el 1 kxf]) in
  let gfhb = SPECL [`g:tls_ghost`; `m:num`] S2N_RRT_GF_HB in
  let iost' = rrt_pq_prove [("h",el 2 kxf); ("fl",el 2 gf); ("hb",gfhb)]
    (rrt_parse "s2n_srv_io_state conn (tls_g_fl (s2n_rio_gf g m)) \
                (tls_g_hb (s2n_rio_gf g m)) s'")
    (REWRITE_TAC[s2n_srv_io_state; el 2 gf; gfhb] THEN
     MESON_TAC[NOT_CONS_NIL; el 2 kxf]) in
  let kk' = rrt_pq_flatc (rrt_rf_th "kn_ka_kr") in
  let ksplit = SPECL (rrs_h5_args S2N_RIO_K_SPLIT hp g1 `s':armstate`)
                     S2N_RIO_K_SPLIT in
  let k' = rrt_fb_eq "k" (SYM ksplit)
    (end_itlist CONJ [el 0 kk'; el 1 kk'; el 2 kk'; kx']) in
  let hsplit = SPECL (rrs_h5_args S2N_MP_HEAD_SPLIT hp g1 `s':armstate`)
                     S2N_MP_HEAD_SPLIT in
  rrt_fb_eq "head" (SYM hsplit)
    (end_itlist CONJ
      [el 2 gf; wire'; inv'; CONJUNCT2 rd'; k'; pending'; inrel'; posok';
       status'; bufs'; shape'; blobs'; iost']);;

(* ------------------------------------------------------------------------- *)
(* The blocked outcome.                                                      *)
(* ------------------------------------------------------------------------- *)

let rrt_fb_final (bz:bool) : tactic =
  W(fun (asl,w) ->
    rrt_rf_prepare asl;
    let hp = rrt_fb_prefix bz in
    let n x = rrt_rf_gets x in
    let eqv x = rrt_rf_eqv x in
    let gfs = map snd (filter (fun (nm,_) -> nm = "gf") !rrt_rf_f) in
    let head = rrt_fb_head bz hp in
    let blk = rrt_rf_get rrt_blk in
    let eloc = MP (n "read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
                      word 201326592 ==> read (memory :> bytes32 eloc) s' = \
                      word 11") blk in
    let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
      n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
      n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
    let m_le = rw (n "m <= LENGTH (inp st)") in
    let incompl = rrt_rf_th "fb_incompl" in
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
                 `g:tls_ghost`; `m:num`] S2N_RRT_STEP_BLOCKED_G)
         (end_itlist CONJ
            [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
             n "tls_g_S g = tls_g_wire P g"; m_le; incompl; fair]) in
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

let S2N_RRT_RDF_FRAG_B = prove(S2N_RRT_RDF_FRAG_B_STMT,
  rrt_rf_setup_tac THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hq:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      can (find_term (fun t -> t = `1704`)) (concl th))) THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrt_fb_final true; rrt_fb_final false]);;
