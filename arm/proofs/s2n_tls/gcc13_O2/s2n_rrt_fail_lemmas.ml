(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the parts s2n_int_shape and  *)
(* s2n_int_blobs of the invariant at the state after a call, from their     *)
(* instances at the state before, for the outcomes that fail (the           *)
(* allocation, the fragment incomplete, the header rejected, the record that *)
(* does not parse): the same lemmas for all of them.                         *)
(*                                                                           *)
(* The two parts read the blobs of the stuffers header_in, buffer_in, in,    *)
(* out and alert_in and the blob of handshake.io (shape). The lemmas say     *)
(* that they hold at s' if                                                   *)
(*  - the fields of the stuffers that the call does not write (header_in,    *)
(*    out, alert_in, handshake.io) have the same bytes at s' as at s (the    *)
(*    fields are listed: they are those that the parts read; each follows    *)
(*    from the bytes of the connection that the call keeps);                 *)
(*  - the fields of the stuffers that it writes (the blob and the flags of   *)
(*    buffer_in, and the blob and the flags of in) have the values bd, bs,   *)
(*    ba, bg, bfl (buffer_in) and id, is, ia, ifl (in) at s', that satisfy   *)
(*    the conditions that the parts have for them.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_lemmas.ml";;

let rrt_fl_kept (fields:(int*int) list) : term =
  list_mk_conj (map (fun (k,bits) ->
    parse_term (Printf.sprintf
      "read (memory :> bytes%d (word_add (conn:int64) (word %d))) \
         (s':armstate) = \
       read (memory :> bytes%d (word_add conn (word %d))) (s:armstate)"
      bits k bits k)) fields);;

let rrt_fl_shape_kept =
  rrt_fl_kept [1632,64; 1640,32; 1752,64; 1760,32; 1788,8; 1816,64; 1824,32;
               1872,64; 1880,32];;

let rrt_fl_blobs_kept =
  rrt_fl_kept [1632,64; 1640,32; 1644,32; 1668,8; 1752,64; 1760,32; 1764,32;
               1768,8; 1788,8; 1816,64; 1824,32; 1828,32; 1852,8];;

(* the new values of the fields that the call writes *)

let rrt_fl_values =
 `read (memory :> bytes64 (word_add (conn:int64) (word 1672))) (s':armstate) =
    (bd:int64) /\
  read (memory :> bytes32 (word_add conn (word 1680))) s' = (bs:int32) /\
  read (memory :> bytes8 (word_add conn (word 1708))) s' = (bfl':byte) /\
  (bit 0 bfl' <=> bit 0 (read (memory :> bytes8 (word_add conn (word 1708)))
                          (s:armstate))) /\
  read (memory :> bytes64 (word_add conn (word 1712))) s' = (id:int64) /\
  read (memory :> bytes32 (word_add conn (word 1720))) s' = (is:int32)`;;

let S2N_RRT_SHAPEG_STMT =
  mk_forall(`conn:int64`,mk_forall(`s:armstate`,mk_forall(`s':armstate`,
   list_mk_forall([`bd:int64`; `bs:int32`; `bfl':byte`; `id:int64`;
                   `is:int32`],
     mk_imp(list_mk_conj
       [rrt_fl_shape_kept; rrt_fl_values;
        `(bd:int64) = word 0 ==> (bs:int32) = word 0`;
        `(id:int64) = word 0 ==> (is:int32) = word 0`;
        `s2n_int_shape (conn:int64) (s:armstate)`],
       `s2n_int_shape (conn:int64) (s':armstate)`)))));;

let rrt_fl_part_tac (defs:thm list) : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE (defs @ [ALL; LET_DEF; LET_END_DEF;
                                       S2N_RRT_WORD_NEST])) THEN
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
  REWRITE_TAC (defs @ [ALL; LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST]) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]];;

let S2N_RRT_SHAPEG = prove(S2N_RRT_SHAPEG_STMT,
  rrt_fl_part_tac [s2n_int_shape]);;

(* the blobs: the conditions that the parts have for the blobs that the     *)
(* call writes, for the new values (the bits 0 and 1 of the flags of         *)
(* buffer_in are those of before)                                            *)

let rrt_fl_bvalues =
 `read (memory :> bytes64 (word_add (conn:int64) (word 1672))) (s':armstate) =
    (bd:int64) /\
  read (memory :> bytes32 (word_add conn (word 1680))) s' = (bs:int32) /\
  read (memory :> bytes32 (word_add conn (word 1684))) s' = (ba:int32) /\
  read (memory :> bytes8 (word_add conn (word 1688))) s' = (bg:byte) /\
  read (memory :> bytes8 (word_add conn (word 1708))) s' = (bfl':byte) /\
  (bit 0 bfl' <=> bit 0 (read (memory :> bytes8 (word_add conn (word 1708)))
                          (s:armstate))) /\
  (bit 1 bfl' <=> bit 1 (read (memory :> bytes8 (word_add conn (word 1708)))
                          s)) /\
  read (memory :> bytes64 (word_add conn (word 1712))) s' = (id:int64) /\
  read (memory :> bytes32 (word_add conn (word 1720))) s' = (is:int32) /\
  read (memory :> bytes32 (word_add conn (word 1724))) s' = (ia:int32) /\
  read (memory :> bytes8 (word_add conn (word 1748))) s' = (ifl:byte)`;;

let rrt_fl_bi =
 `val (bd:int64) + val (bs:int32) < 2 EXP 64 /\
  val bs <= val (ba:int32) /\ (bd = word 0 ==> val ba = 0) /\
  (~(bd = word 0)
   ==> MEM (bd,val ba) ((live:H->(int64#num)list) (h':H))) /\
  (bd = word 0 ==> ~bit 2 (bfl':byte)) /\
  (~(bd = word 0) ==> bit 0 (bg:byte)) /\
  (~(bd = word 0) ==> 16384 <= val bs)`;;

let rrt_fl_in =
 `val (id:int64) + val (is:int32) < 2 EXP 64 /\
  (bit 0 (ifl:byte)
   ==> val is <= val (ia:int32) /\ (id = word 0 ==> val ia = 0) /\
       (~(id = word 0)
        ==> MEM (id,val ia) ((live:H->(int64#num)list) (h':H)))) /\
  (bit 0 ifl ==> id = word 0 /\ is = word 0 /\ ia = word 0)`;;

let S2N_RRT_BLOBSG_STMT =
  list_mk_forall([`conn:int64`; `live:H->(int64#num)list`; `h':H`;
                  `s:armstate`; `s':armstate`; `bd:int64`; `bs:int32`;
                  `ba:int32`; `bg:byte`; `bfl':byte`; `id:int64`; `is:int32`;
                  `ia:int32`; `ifl:byte`],
    mk_imp(list_mk_conj
      [rrt_fl_blobs_kept; rrt_fl_bvalues; rrt_fl_bi; rrt_fl_in;
       `s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h':H)
          (s:armstate)`],
      `s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h':H)
         (s':armstate)`));;

let S2N_RRT_BLOBSG = prove(S2N_RRT_BLOBSG_STMT,
  rrt_fl_part_tac [s2n_int_blobs]);;

(* the lemma at the arguments args, its hypotheses from the facts (each      *)
(* atomic conjunct of the antecedent by its term)                            *)

let rrt_fl_apply (lem:thm) (args:term list) (facts:thm list) : thm =
  let inst = SPECL args lem in
  let rec go (w:term) : thm =
    if is_conj w then CONJ (go (lhand w)) (go (rand w))
    else try find (fun th -> aconv (concl th) w) facts
         with Failure _ ->
           failwith ("rrt_fl_apply: " ^ string_of_term w) in
  MP inst (go (lhand (concl inst)));;
