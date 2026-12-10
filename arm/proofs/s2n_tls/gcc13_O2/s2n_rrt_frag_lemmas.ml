(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the parts of the head        *)
(* invariant at the state after a call that blocks with the header complete  *)
(* and the fragment incomplete (S2N_RRT_RDF_FRAG_B), in the style of         *)
(* S2N_RRT_SHAPEG and S2N_RRT_BLOBSG of s2n_rrt_fail_lemmas.ml: the cursors  *)
(* and the blobs of header_in, buffer_in and in have new values, the other   *)
(* fields that a part reads are as before, and the conditions that the part  *)
(* has for the new values hold.                                              *)
(*  - S2N_RRT_BUFSG: s2n_int_bufs (the stuffers out, alert_in and            *)
(*    handshake.io, the size and the flags of header_in are as before);      *)
(*  - S2N_RRT_INRELG, S2N_RRT_PENDG: s2n_srv_in_rel and the pending bytes    *)
(*    (the five bytes of the header and the fragment read, which is the view *)
(*    `in` at the offset 5 of the block of buffer_in);                       *)
(*  - S2N_RRT_POSOKG, S2N_RRT_STATUSG: the position and the status, which    *)
(*    the call does not write;                                               *)
(*  - S2N_RRT_GF_INV_FRAG, S2N_RRT_GF_HB: the abstract state of the bytes    *)
(*    read when they are an incomplete record.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_fail_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ok_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_bhead_lemmas.ml";;

(* the fields of the stuffers that the call does not write *)

let rrt_fl_bufs_kept =
  rrt_fl_kept [1632,64; 1640,32; 1668,8; 1752,64; 1760,32; 1776,32; 1780,32;
               1784,32; 1788,8; 1816,64; 1824,32; 1840,32; 1844,32; 1848,32;
               1852,8; 1872,64; 1880,32; 1896,32; 1900,32; 1904,32; 1908,8];;

(* the new values of the fields that it writes: the cursors of header_in    *)
(* (hrc, hwc, hhm), the blob, the cursors and the flags of buffer_in, the   *)
(* blob, the cursors and the flags of in                                    *)

let rrt_fl_bufs_values =
 `read (memory :> bytes32 (word_add (conn:int64) (word 1656))) (s':armstate) =
    word hrc /\
  read (memory :> bytes32 (word_add conn (word 1660))) s' = word hwc /\
  read (memory :> bytes32 (word_add conn (word 1664))) s' = word hhm /\
  read (memory :> bytes64 (word_add conn (word 1672))) s' = (bd:int64) /\
  read (memory :> bytes32 (word_add conn (word 1680))) s' = (bs:int32) /\
  read (memory :> bytes32 (word_add conn (word 1696))) s' = word brc /\
  read (memory :> bytes32 (word_add conn (word 1700))) s' = word bwc /\
  read (memory :> bytes32 (word_add conn (word 1704))) s' = word bhm /\
  read (memory :> bytes8 (word_add conn (word 1708))) s' = (bfl:byte) /\
  read (memory :> bytes64 (word_add conn (word 1712))) s' = (id:int64) /\
  read (memory :> bytes32 (word_add conn (word 1720))) s' = (is:int32) /\
  read (memory :> bytes32 (word_add conn (word 1736))) s' = word irc /\
  read (memory :> bytes32 (word_add conn (word 1740))) s' = word iwc /\
  read (memory :> bytes32 (word_add conn (word 1744))) s' = word ihm /\
  read (memory :> bytes8 (word_add conn (word 1748))) s' = (ifl:byte)`;;

let rrt_fl_bufs_cond =
 `hrc <= hwc /\ hwc <= hhm /\
  hhm <= val (read (memory :> bytes32 (word_add (conn:int64) (word 1640)))
                (s:armstate)) /\
  brc <= bwc /\ bwc <= bhm /\ bhm <= val (bs:int32) /\
  irc <= iwc /\ iwc <= ihm /\ ihm <= val (is:int32) /\
  hrc < 2 EXP 32 /\ hwc < 2 EXP 32 /\ hhm < 2 EXP 32 /\ brc < 2 EXP 32 /\
  bwc < 2 EXP 32 /\ bhm < 2 EXP 32 /\ irc < 2 EXP 32 /\ iwc < 2 EXP 32 /\
  ihm < 2 EXP 32 /\
  (bit 0 (bfl:byte)
   ==> bd = word 0 \/ MEM (bd,val bs) ((live:H->(int64#num)list) (h':H))) /\
  (bit 0 (ifl:byte)
   ==> id = word 0 \/ MEM (id,val is) (live h')) /\
  (id = word 0 \/ (id = word_add (bd:int64) (word 5) /\
                   val is + 5 <= val bs)) /\
  (~(bd = word 0) ==> val bs = 16384) /\
  (!b. MEM b (live (h:H)) ==> MEM b (live h'))`;;

let S2N_RRT_BUFSG_STMT =
  list_mk_forall([`conn:int64`; `live:H->(int64#num)list`; `h:H`; `h':H`;
                  `s:armstate`; `s':armstate`; `bd:int64`; `bs:int32`;
                  `bfl:byte`; `id:int64`; `is:int32`; `ifl:byte`; `hrc:num`;
                  `hwc:num`; `hhm:num`; `brc:num`; `bwc:num`; `bhm:num`;
                  `irc:num`; `iwc:num`; `ihm:num`],
    mk_imp(list_mk_conj
      [rrt_fl_bufs_kept; rrt_fl_bufs_values; rrt_fl_bufs_cond;
       `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
          (s:armstate)`],
      `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h':H)
         (s':armstate)`));;

let () = if frees S2N_RRT_BUFSG_STMT <> [] then
  failwith "S2N_RRT_BUFSG_STMT has frees";;

(* the values of the cursors as numbers, then the tactic of the parts      *)

let rrt_fl_val32s : tactic =
  MAP_EVERY (fun v ->
    FIRST_ASSUM(fun th ->
      if concl th = mk_binop `(<):num->num->bool` v `2 EXP 32`
      then ASSUME_TAC(MATCH_MP rrs_val_word_small th) else NO_TAC))
    [`hrc:num`; `hwc:num`; `hhm:num`; `brc:num`; `bwc:num`; `bhm:num`;
     `irc:num`; `iwc:num`; `ihm:num`];;

(* a condition on a block that the call does not write: it holds of the old *)
(* heap and the live blocks of the old heap are live in the new one         *)

let rrt_fl_mono_goal : tactic = fun (asl,w) ->
  let mono = find (fun th -> aconv (concl th)
    `!b. MEM b ((live:H->(int64#num)list) (h:H)) ==> MEM b (live (h':H))`)
    (map snd asl) in
  let w0 = subst [`h:H`,`h':H`] w in
  let old = find (fun th -> aconv (concl th) w0) (map snd asl) in
  MESON_TAC [old; mono] (asl,w);;

let S2N_RRT_BUFSG = prove(S2N_RRT_BUFSG_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN rrt_fl_val32s THEN
  RULE_ASSUM_TAC(REWRITE_RULE [s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF;
                               LET_END_DEF; S2N_RRT_WORD_NEST]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then STRIP_ASSUME_TAC th else NO_TAC)) THEN
  (fun (asl,w) ->
    let atoms = filter (fun th -> let c = concl th in
      not (is_imp c || is_eq c || is_conj c || is_disj c))
      (map snd asl) in
    (RULE_ASSUM_TAC(fun th ->
       if is_imp(concl th) then REWRITE_RULE atoms th else th) THEN
     REPEAT(FIRST_X_ASSUM(fun th ->
       if is_conj(concl th) then STRIP_ASSUME_TAC th else NO_TAC)))
     (asl,w)) THEN
  REWRITE_TAC [s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF; LET_END_DEF;
               S2N_RRT_WORD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; rrt_fl_mono_goal; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The parts of the invariant that read the cursors and the blob of `in` at  *)
(* the state after a call that completes the header and reads k bytes of the *)
(* fragment into buffer_in: the stuffer `in` is the view of those bytes at   *)
(* the offset 5 of the block bd (its read cursor is 0, its write cursor k),  *)
(* and the cursors of buffer_in are 5 + k.                                   *)
(* ------------------------------------------------------------------------- *)

let rrt_fl_k_vals =
 `read (memory :> bytes32 (word_add (conn:int64) (word 1660))) (s':armstate) =
    word 5 /\
  read (memory :> bytes64 (word_add conn (word 1672))) s' = (bd:int64) /\
  read (memory :> bytes32 (word_add conn (word 1696))) s' = word (5 + k) /\
  read (memory :> bytes32 (word_add conn (word 1700))) s' = word (5 + k) /\
  read (memory :> bytes64 (word_add conn (word 1712))) s' =
    word_add bd (word 5) /\
  read (memory :> bytes32 (word_add conn (word 1736))) s' = word 0 /\
  read (memory :> bytes32 (word_add conn (word 1740))) s' = word k`;;

let S2N_RRT_INRELG_STMT =
  list_mk_forall([`conn:int64`; `s':armstate`; `bd:int64`; `k:num`],
    mk_imp(list_mk_conj
      [rrt_fl_k_vals; `~(bd:int64 = word 0)`; `val (bd:int64) + 5 < 2 EXP 64`;
       `5 + k < 2 EXP 32`],
      `s2n_srv_in_rel (conn:int64) (s':armstate)`));;

let () = if frees S2N_RRT_INRELG_STMT <> [] then
  failwith "S2N_RRT_INRELG_STMT has frees";;

let S2N_RRT_INRELG = prove(S2N_RRT_INRELG_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k < 2 EXP 32` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (bd:int64) (word 5) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRT_ADD_NZ THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val (word (5 + k):int32) = 5 + k /\ val (word k:int32) = k`
    ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC rrs_val_word_small THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_srv_in_rel; LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[rrs_val5; VAL_WORD_0] THEN ARITH_TAC);;

(* the pending bytes: the header bytes, then the bytes of the fragment read *)

let S2N_RRT_PENDG_STMT =
 `!(conn:int64) (s':armstate) (bd:int64) k hb frag.
    read (memory :> bytes32 (word_add conn (word 1660))) s' = word 5 /\
    read (memory :> bytes64 (word_add conn (word 1712))) s' =
      word_add bd (word 5) /\
    read (memory :> bytes32 (word_add conn (word 1736))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn (word 1740))) s' = word k /\
    k < 2 EXP 32 /\
    read (memory :> bytelist (word_add conn (word 1624),5)) s' = hb /\
    read (memory :> bytelist (word_add bd (word 5),k)) s' = frag
    ==> s2n_srv_pending_in conn s' = APPEND hb frag`;;

let () = if frees S2N_RRT_PENDG_STMT <> [] then
  failwith "S2N_RRT_PENDG_STMT has frees";;

let S2N_RRT_PENDG = prove(S2N_RRT_PENDG_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val (word k:int32) = k` ASSUME_TAC THENL
   [MATCH_MP_TAC rrs_val_word_small THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_srv_pending_in; LET_DEF; LET_END_DEF;
              S2N_RRT_WORD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[rrs_val5; VAL_WORD_0; WORD_ADD_0; SUB_0]);;

let S2N_RRT_POSOKG = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     read (memory :> bytes32 (word_add conn (word 2060))) s' =
     read (memory :> bytes32 (word_add conn (word 2060))) s /\
     read (memory :> bytes32 (word_add conn (word 2032))) s' =
     read (memory :> bytes32 (word_add conn (word 2032))) s /\
     s2n_srv_pos_ok conn s
     ==> s2n_srv_pos_ok conn s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_pos_ok; LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RRT_STATUSG = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     read (memory :> bytes32 (word_add conn (word 1792))) s' =
     read (memory :> bytes32 (word_add conn (word 1792))) s /\
     s2n_srv_in_status conn s
     ==> s2n_srv_in_status conn s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_in_status; LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The abstract state of the incomplete fragment.                            *)
(* ------------------------------------------------------------------------- *)

(* the abstract facts of the incomplete fragment *)
let S2N_RRT_GF_INV_FRAG = prove
 (`!P cfg (g:tls_ghost) m.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     m <= LENGTH (tls_g_inp g) /\
     tls_rec_incomplete
       (APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g)))
     ==> tls_inv_abs P cfg (s2n_rio_gf g m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `F`; `F`; `g:tls_ghost`;
                `m:num`] S2N_RRT_STEP_BLOCKED_G) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tls_step; tls_oc_post; tls_inv_abs] THEN MESON_TAC[]);;

let S2N_RRT_GF_HB = prove
 (`!(g:tls_ghost) m. tls_g_hb (s2n_rio_gf g m) = tls_g_hb g`,
  REWRITE_TAC[tls_g_hb; S2N_RRS_GF_FIELDS]);;
