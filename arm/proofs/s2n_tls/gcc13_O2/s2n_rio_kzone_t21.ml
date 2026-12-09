(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The zone of the alert call of s2n_handshake_read_io (the piece T21): the  *)
(* part of memory that the memory part K of the invariant reads and that the *)
(* call does not write, with the classification, agreement and transfer      *)
(* lemmas for the blindness lemma S2N_RT21_KBLIND (s2n_rio_t21_kblind_spec.  *)
(* ml; the proof is in s2n_rio_t21_kblind_proof.ml).                         *)
(*                                                                           *)
(* The call writes nine fields of the connection (the cursors and the flags  *)
(* of header_in, buffer_in and the stuffer `in`, in_status, the fields of    *)
(* alert_in and error_alert_received, read_closed and write_closed), the     *)
(* inline buffer of header_in, the bytes that `in` views inside the block of *)
(* buffer_in, the stack window and the thread-local block (s2n_rio_ah_w).    *)
(* The zone is the rest, as that of the read (s2n_rio_kzone.ml, of which     *)
(* this file is a copy for another list of regions: the same lemmas, with    *)
(* the prefix s2n_rkt_): the pieces of the connection that the call does not *)
(* write (s2n_rkt_cpieces), the known regions (the first page, the image,    *)
(* its data, the region of AWS-LC and the callbacks' region, which the call  *)
(* does not write), and the live blocks other than the connection and the    *)
(* block of buffer_in. The agreement of two states that agree outside the    *)
(* written regions, without exception for the free bytes of the allocator    *)
(* (the call has no allocator regions in its frame), gives the transfer of   *)
(* every part of K (the table s2n_rkt_xf_table, built as that of the         *)
(* invariant owner in s2n_inv_xfer.ml). The bits of the flags bytes that the *)
(* call writes and the invariant reads (the ownership of the blobs of the    *)
(* stuffers: s2n_owned) are hypotheses of the heap part (S2N_RKT_HEAPK_XF).  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_kblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_x.ml";;

let s2n_rkt_cpieces = new_definition
 `s2n_rkt_cpieces (conn:int64) : (int64#num)list =
    [conn,1624;
      word_add conn (word 1629),27;
      word_add conn (word 1669),27;
      word_add conn (word 1704),4;
      word_add conn (word 1709),3;
      word_add conn (word 1752),40;
      word_add conn (word 1796),12;
      word_add conn (word 1810),30;
      word_add conn (word 1853),7;
      word_add conn (word 1868),252;
      word_add conn (word 2128),2152]`;;

let s2n_rkt_known = new_definition
 `s2n_rkt_known (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num) :
    (int64#num)list =
    [word 0,4096; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
     ka,kl; io,iol]`;;


let s2n_rkt_zone = new_definition
 `s2n_rkt_zone (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num)
    (conn:int64) (L:(int64#num)list) : (int64#num)list =
    APPEND (s2n_rkt_cpieces conn)
     (APPEND (s2n_rkt_known pc ka kl io iol)
             (FILTER (\b. ~(b = (conn,s2n_connection_size))) L))`;;


let s2n_rkt_zc = new_definition
 `s2n_rkt_zc (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num) (conn:int64)
    (L:(int64#num)list) (R:(int64#num)list) <=>
    ALL (\r. SND r = 0 \/
             EX (contained r) (s2n_rkt_zone pc ka kl io iol conn L)) R`;;


let s2n_rkt_zf = new_definition
 `s2n_rkt_zf (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num) (conn:int64)
    (L:(int64#num)list) (W:(int64#num)list) <=>
    ALL (\w. ALL (nonoverlapping w)
               (s2n_rkt_zone pc ka kl io iol conn L)) W`;;


let S2N_RKT_ZC_NIL = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L []`,
  REWRITE_TAC[s2n_rkt_zc; ALL]);;


let S2N_RKT_ZC_CONS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) r R.
     s2n_rkt_zc pc ka kl io iol conn L (CONS r R) <=>
     (SND r = 0 \/ EX (contained r)
                       (s2n_rkt_zone pc ka kl io iol conn L)) /\
     s2n_rkt_zc pc ka kl io iol conn L R`,
  REWRITE_TAC[s2n_rkt_zc; ALL]);;


let S2N_RKT_ZC_APPEND = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) A B.
     s2n_rkt_zc pc ka kl io iol conn L (APPEND A B) <=>
     s2n_rkt_zc pc ka kl io iol conn L A /\
     s2n_rkt_zc pc ka kl io iol conn L B`,
  REWRITE_TAC[s2n_rkt_zc; ALL_APPEND]);;


let S2N_RKT_ZC_SUB = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (r:int64#num) (b:int64#num).
     contained r b /\
     (SND b = 0 \/ EX (contained b)
                      (s2n_rkt_zone pc ka kl io iol conn L))
     ==> SND r = 0 \/ EX (contained r)
                         (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
    SPEC_TAC(`b:int64#num`,`b:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; SND; CONTAINED] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    ASM_CASES_TAC `p2_1 = 0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
    EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]]);;


let S2N_RKT_ZONE_LIVE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (b:int64#num) (r:int64#num).
     MEM b L /\ ~(b = (conn,s2n_connection_size)) /\ contained r b
     ==> EX (contained r) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_rkt_zone; S2N_EX_APPEND] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[MEM_FILTER]);;


let S2N_RKT_ZONE_KNOWN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (b:int64#num) (r:int64#num).
     MEM b (s2n_rkt_known pc ka kl io iol) /\ contained r b
     ==> EX (contained r) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_rkt_zone; S2N_EX_APPEND] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]);;


(* a region of the connection that is inside a piece *)
let S2N_RKT_PIECE = prove
 (`!(conn:int64) q m k n.
     q <= k /\ k + n <= q + m /\ q + m <= 4280
     ==> contained (word_add conn (word k),n) (word_add conn (word q),m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add conn (word k):int64 =
                word_add (word_add conn (word q)) (word(k - q))`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV THEN
                    ASM_ARITH_TAC]]);;


let s2n_rkt_piece_tac : tactic =
  FIRST [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
         CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
         MATCH_MP_TAC S2N_RKT_PIECE THEN ASM_ARITH_TAC] THEN NO_TAC;;


let S2N_RKT_ZONE_CONN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) k n.
     (k + n <= 1624 \/
      1629 <= k /\ k + n <= 1656 \/
      1669 <= k /\ k + n <= 1696 \/
      1704 <= k /\ k + n <= 1708 \/
      1709 <= k /\ k + n <= 1712 \/
      1752 <= k /\ k + n <= 1792 \/
      1796 <= k /\ k + n <= 1808 \/
      1810 <= k /\ k + n <= 1840 \/
      1853 <= k /\ k + n <= 1860 \/
      1868 <= k /\ k + n <= 2120 \/
      2128 <= k /\ k + n <= 4280)
     ==> EX (contained (word_add conn (word k),n))
            (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rkt_zone; S2N_EX_APPEND; s2n_rkt_cpieces; EX] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  DISJ1_TAC THEN
  REPEAT (FIRST [DISJ1_TAC THEN s2n_rkt_piece_tac; DISJ2_TAC]) THEN
  TRY s2n_rkt_piece_tac);;


(* ========================================================================= *)
(* The read sets that are fields of the connection, and the known regions    *)
(* ========================================================================= *)

let S2N_RKT_ZONE_PTR_FIELD = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (p:int64) sz k n.
     k + n <= 4096 /\ k + n <= sz /\ sz < 2 EXP 64 /\ ~(sz =
       s2n_connection_size) /\
     (p = word 0 \/ MEM (p,sz) L)
     ==> EX (contained (word_add p (word k),n))
            (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC S2N_RKT_ZONE_KNOWN THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_rkt_known; MEM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC S2N_RKT_ZONE_LIVE THEN EXISTS_TAC `(p:int64,sz:num)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN ASM_REWRITE_TAC[]]);;


let S2N_RKT_FIELDS_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_RKT_ZC_NIL; S2N_RKT_ZC_CONS; S2N_RKT_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_CONN THEN
  CONV_TAC NUM_REDUCE_CONV;;


let S2N_RKT_ZC_FPL_FIELDS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_fields conn)`,
  REPEAT GEN_TAC THEN S2N_RKT_FIELDS_TAC [s2n_fpl_fields]);;


let S2N_RKT_ZC_FPL_CB = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_cb conn)`,
  REPEAT GEN_TAC THEN S2N_RKT_FIELDS_TAC [s2n_fpl_cb]);;


let S2N_RKT_ZC_FPL_HEAP = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_heap conn)`,
  REPEAT GEN_TAC THEN S2N_RKT_FIELDS_TAC [s2n_fpl_heap]);;


let S2N_RKT_ZC_FPL_SCHEME = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_scheme conn)`,
  REPEAT GEN_TAC THEN S2N_RKT_FIELDS_TAC [s2n_fpl_scheme]);;


(* the known regions *)
let S2N_RKT_KNOWN_ATOM_TAC : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_KNOWN THEN
  FIRST (map (fun b ->
    (EXISTS_TAC b THEN CONJ_TAC THENL
      [REWRITE_TAC[s2n_rkt_known; MEM];
       FIRST [REWRITE_TAC[CONTAINED_REFL] THEN NO_TAC;
              MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN
              CONV_TAC NUM_REDUCE_CONV]]) THEN NO_TAC)
    [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
     `(word(pc + 1016080):int64,205832)`; `(ka:int64,kl:num)`;
     `(io:int64,iol:num)`]);;


let S2N_RKT_ZC_FPL_ENV = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_env pc)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fpl_env; S2N_RKT_ZC_CONS; S2N_RKT_ZC_NIL] THEN
  S2N_RKT_KNOWN_ATOM_TAC);;


let S2N_RKT_ZC_KA = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L [ka,kl]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_RKT_ZC_CONS; S2N_RKT_ZC_NIL] THEN
  S2N_RKT_KNOWN_ATOM_TAC);;


let S2N_RKT_ZC_FPL_HIO = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_hio conn)`,
  REPEAT GEN_TAC THEN S2N_RKT_FIELDS_TAC [s2n_fpl_hio]);;


(* ========================================================================= *)
(* Blocks that are not the connection or the block of buffer_in              *)
(* ========================================================================= *)

let s2n_rkt_blk_ok = new_definition
 `s2n_rkt_blk_ok (conn:int64) (L:(int64#num)list) (d:int64) (size:num) <=>
    d = word 0 \/ size = 0 \/
    MEM (d,size) L /\ ~((d,size) = (conn,s2n_connection_size))`;;


let S2N_RKT_NONOV_NE = prove
 (`!(x:int64#num) (y:int64#num).
     nonoverlapping x y /\ ~(SND x = 0) ==> ~(x = y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SND; PAIR_EQ] THEN STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  ASM_MESON_TAC[S2N_CONTAINED_NONEMPTY_OVERLAP; CONTAINED_REFL; SND]);;


let S2N_RKT_CONTAINED_NONOV = prove
 (`!(r:int64#num) (b:int64#num).
     contained r b /\ nonoverlapping r b ==> SND r = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int64#num`; `b:int64#num`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ASM_CASES_TAC `SND(r:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;


(* the facts about the twelve owned regions that are used: the connection   *)
(* and the block of buffer_in (the seventh) are apart from the others       *)
let S2N_RKT_PW12 = prove
 (`!(x0:int64#num) (x1:int64#num) (x2:int64#num) (x3:int64#num)
    (x4:int64#num) (x5:int64#num) (x6:int64#num) (x7:int64#num)
    (x8:int64#num) (x9:int64#num) (x10:int64#num) (x11:int64#num).
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> nonoverlapping x0 x1 /\ nonoverlapping x0 x2 /\
         nonoverlapping x0 x3 /\ nonoverlapping x0 x4 /\
         nonoverlapping x0 x5 /\ nonoverlapping x0 x6 /\
         nonoverlapping x0 x7 /\ nonoverlapping x0 x8 /\
         nonoverlapping x0 x9 /\ nonoverlapping x0 x10 /\
         nonoverlapping x0 x11 /\
         nonoverlapping x1 x6 /\ nonoverlapping x2 x6 /\
         nonoverlapping x3 x6 /\ nonoverlapping x4 x6 /\
         nonoverlapping x5 x6 /\ nonoverlapping x6 x7 /\
         nonoverlapping x6 x8 /\ nonoverlapping x6 x9 /\
         nonoverlapping x6 x10 /\ nonoverlapping x6 x11 /\
         nonoverlapping x7 x6 /\ nonoverlapping x8 x6 /\
         nonoverlapping x9 x6 /\ nonoverlapping x10 x6 /\
         nonoverlapping x11 x6`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]);;


let S2N_RKT_BLK_OK_OF = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (bh:int64#num)
    (d:int64) size.
     (SND (s2n_fp_blk d size) = 0 \/ MEM (s2n_fp_blk d size) (live h)) /\
     nonoverlapping (conn,s2n_connection_size) (s2n_fp_blk d size) /\
     nonoverlapping (s2n_fp_blk d size) bh
     ==> s2n_rkt_blk_ok conn (FILTER (\b. ~(b = bh)) (live h)) d size`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkt_blk_ok; s2n_fp_blk; SND] THEN
  ASM_CASES_TAC `d:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `size = 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[MEM_FILTER] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`(d:int64,size:num)`; `bh:int64#num`]
                 S2N_RKT_NONOV_NE) THEN ASM_REWRITE_TAC[SND];
    MP_TAC(SPECL [`(d:int64,size:num)`; `(conn:int64,s2n_connection_size)`]
                 S2N_RKT_NONOV_NE) THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[SND]]);;


(* ========================================================================= *)
(* The foreign regions in the zone                                           *)
(* ========================================================================= *)

let rkt_has_const name tm =
  can (find_term (fun t -> try fst(dest_const t) = name
                           with Failure _ -> false)) tm;;


let rkt_head_is name tm =
  (try fst(dest_const(fst(strip_comb tm))) = name with Failure _ -> false);;


let rkt_is_all tm = rkt_head_is "ALL" tm;;


let rkt_is_all_foreign th =
  rkt_is_all (concl th) && rkt_has_const "s2n_fp_foreign" (concl th);;


let S2N_RKT_HEAP_FACTS_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    if rkt_head_is "s2n_int_heap" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th))
    else NO_TAC);;


(* the shape of the stuffers as assumptions, the offsets of the flags as     *)
(* numerals (bit 0 of the flags byte of buffer_in: the owned region)         *)
let S2N_RKT_SHAPE_TAC : tactic =
  FIRST_ASSUM(fun th ->
    if rkt_head_is "s2n_int_shape" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF; LET_END_DEF;
                            S2N_WORD_ADD_NEST] th)))
    else NO_TAC);;


let S2N_RKT_NONOV_EMPTY = prove
 (`!(r:int64#num) (hd:int64) (hs:num).
     hs = 0 ==> nonoverlapping r (hd,hs)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN ASM_REWRITE_TAC[]);;


let S2N_RKT_ZC_FOREIGN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (hd:int64) (hs:num) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1680))) s) = hs /\
     (hd = word 0 ==> hs = 0)
     ==> s2n_rkt_zc pc ka kl io iol conn (FILTER (\b. ~(b = (hd,hs))) (live h))
           (s2n_fp_foreign cfg conn ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_rkt_zc] THEN
  S2N_RKT_HEAP_FACTS_TAC THEN S2N_RKT_SHAPE_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if rkt_is_all_foreign th then MP_TAC th else NO_TAC) THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN
  STRIP_TAC THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EX]) THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_RKT_ZONE_KNOWN THEN
    FIRST (map (fun b -> (EXISTS_TAC b THEN
        CONJ_TAC THENL [REWRITE_TAC[s2n_rkt_known; MEM]; ASM_REWRITE_TAC[]])
        THEN NO_TAC)
      [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
       `(word(pc + 1016080):int64,205832)`]);
    ASM_CASES_TAC `SND (r:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM] o
      check (fun th -> match concl th with
          Comb(Comb(Const("EX",_),_),_) -> true | _ -> false)) THEN
    FIRST_X_ASSUM(fun th ->
      if rkt_is_all (concl th) && rkt_has_const "s2n_owned" (concl th) &&
         rkt_has_const "nonoverlapping" (concl th) &&
         not (rkt_has_const "SND" (concl th))
      then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
                              th)
      else NO_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    SUBGOAL_THEN `nonoverlapping (r:int64#num) (hd:int64,hs:num)`
      ASSUME_TAC THENL
     [ASM_CASES_TAC `hd:int64 = word 0` THENL
       [MATCH_MP_TAC S2N_RKT_NONOV_EMPTY THEN ASM_MESON_TAC[];
        FIRST_ASSUM(fun th ->
          if rkt_has_const "s2n_fp_blk" (concl th) &&
             rkt_head_is "nonoverlapping" (concl th) &&
             can (find_term (fun t -> t = `1672`)) (concl th)
          then MP_TAC(REWRITE_RULE[s2n_fp_blk;
            ASSUME `read (memory :> bytes64 (word_add conn (word 1672)))
                      (s:armstate) = hd`;
            ASSUME `val(read (memory :> bytes32 (word_add conn (word 1680)))
                          (s:armstate)) = hs`;
            ASSUME `~(hd:int64 = word 0)`;
            ASSUME `bit 0 (read (memory :> bytes8
                            (word_add conn (word 1708))) (s:armstate))`] th)
            THEN REWRITE_TAC[]
          else NO_TAC)];
      ALL_TAC] THEN
    MATCH_MP_TAC S2N_RKT_ZONE_LIVE THEN EXISTS_TAC `b:int64#num` THEN
    ASM_REWRITE_TAC[MEM_FILTER] THEN
    CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[S2N_RKT_CONTAINED_NONOV]]);;


(* ========================================================================= *)
(* The package of facts about the blocks                                     *)
(* ========================================================================= *)

let s2n_rkt_pkg = new_definition
 `s2n_rkt_pkg (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num)
    (cfg:tls_cfg) (ms:(byte list)list) (conn:int64)
    (L:(int64#num)list) (s:armstate) <=>
    MEM (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s,
         s2n_config_size) L /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__prf_space))) s = word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__prf_space))) s,
          s2n_prf_working_space_size) L) /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__handshake__hashes))) s =
     word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__handshake__hashes))) s,
          s2n_handshake_hashes_size) L) /\
    ALL (\off. bit 0 (read (memory :> bytes8
                    (word_add conn (word (off + 36)))) s)
                    ==> s2n_rkt_blk_ok conn L
                         (read (memory :> bytes64
                           (word_add conn (word off))) s)
                         (val(read (memory :> bytes32
                           (word_add conn (word (off + 8)))) s)))
        [s2n_connection__header_in; s2n_connection__in;
         s2n_connection__out; s2n_connection__alert_in] /\
    s2n_rkt_blk_ok conn L
      (read (memory :> bytes64 (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s)
      (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__client_hello__raw_message__size))) s)) /\
    s2n_rkt_zc pc ka kl io iol conn L (s2n_fp_config conn s) /\
    s2n_rkt_zc pc ka kl io iol conn L (s2n_fp_cfg_rel cfg conn s) /\
    s2n_rkt_zc pc ka kl io iol conn L (s2n_fp_cfg_ok conn s) /\
    s2n_rkt_zc pc ka kl io iol conn L (s2n_pol_regions conn s) /\
    s2n_rkt_zc pc ka kl io iol conn L (s2n_fp_suite conn s) /\
    s2n_rkt_zc pc ka kl io iol conn L (s2n_fp_kex conn s) /\
    s2n_rkt_zc pc ka kl io iol conn L (s2n_fp_choice ms conn s)`;;


(* the pointers to the crypto parameters (initial and secure) are NULL or    *)
(* blocks of L: the parts that read inside them need this as well            *)
let s2n_rkt_pkgc = new_definition
 `s2n_rkt_pkgc (conn:int64) (L:(int64#num)list) (s:armstate) <=>
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__initial))) s = word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__initial))) s,
          s2n_crypto_parameters_size) L) /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) s = word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__secure))) s,
          s2n_crypto_parameters_size) L)`;;


let S2N_RKT_MEM_OK = prove
 (`!(live:H->(int64#num)list) (h:H) (bh:int64#num) (c:int64#num).
     MEM c (live h) /\ nonoverlapping bh c /\ ~(SND c = 0)
     ==> MEM c (FILTER (\b. ~(b = bh)) (live h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MEM_FILTER] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:int64#num`; `bh:int64#num`] S2N_RKT_NONOV_NE) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;


let S2N_RKT_PTR_OK = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (bh:int64#num)
    (p:int64) sz.
     (SND (s2n_fp_blk p sz) = 0 \/ MEM (s2n_fp_blk p sz) (live h)) /\
     nonoverlapping (conn,s2n_connection_size) (s2n_fp_blk p sz) /\
     nonoverlapping (s2n_fp_blk p sz) bh /\ ~(sz = 0)
     ==> p = word 0 \/ MEM (p,sz) (FILTER (\b. ~(b = bh)) (live h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `bh:int64#num`; `p:int64`; `sz:num`] S2N_RKT_BLK_OK_OF) THEN
  ASM_REWRITE_TAC[s2n_rkt_blk_ok] THEN MESON_TAC[]);;


let S2N_RKT_PKG_TAC : tactic =
  FIRST [MATCH_MP_TAC S2N_RKT_MEM_OK THEN
         ASM_REWRITE_TAC[SND; ARITH_EQ] THEN NO_TAC;
         MATCH_MP_TAC S2N_RKT_PTR_OK THEN EXISTS_TAC `conn:int64` THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         DISCH_TAC THEN
         POP_ASSUM(fun c -> ASSUME_TAC c THEN
                   RULE_ASSUM_TAC(REWRITE_RULE[c]) THEN ASSUME_TAC c) THEN
         MATCH_MP_TAC S2N_RKT_BLK_OK_OF THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         MATCH_MP_TAC S2N_RKT_BLK_OK_OF THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC];;


let S2N_RKT_PKG_OF = prove
 (`!pc ka kl io iol cfg ms (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1680))) s) = hs /\
     (hd = word 0 ==> hs = 0)
     ==> s2n_rkt_pkg pc ka kl io iol cfg ms conn
           (FILTER (\b. ~(b = (hd,hs))) (live h)) s /\
         s2n_rkt_pkgc conn (FILTER (\b. ~(b = (hd,hs))) (live h)) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(SPECL [`ka:int64`; `kl:num`; `io:int64`; `iol:num`]
                 (MATCH_MP S2N_RKT_ZC_FOREIGN th)) THEN
    STRIP_ASSUME_TAC th) THEN
  S2N_RKT_HEAP_FACTS_TAC THEN S2N_RKT_SHAPE_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if rkt_head_is "PAIRWISE" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_RKT_PW12
           (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if rkt_is_all (concl th) && rkt_has_const "s2n_owned" (concl th) &&
       rkt_has_const "MEM" (concl th) && rkt_has_const "SND" (concl th) &&
       not (rkt_has_const "nonoverlapping" (concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF;
                                           LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if rkt_is_all (concl th) && rkt_head_is "s2n_owned" (rand(concl th)) &&
       rkt_has_const "nonoverlapping" (concl th) &&
       not (rkt_has_const "MEM" (concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF;
                                           LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `bit 0 (read (memory :> bytes8 (word_add conn (word 1708)))
             (s:armstate))`]) THEN
  SUBGOAL_THEN
   `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1672)))
                  (s:armstate))
               (val (read (memory :> bytes32 (word_add conn (word 1680))) s))
    = (hd:int64,hs:num)` ASSUME_TAC THENL
   [ASM_CASES_TAC `hd:int64 = word 0` THENL
     [SUBGOAL_THEN `hs:num = 0` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[s2n_fp_blk]];
      ASM_REWRITE_TAC[s2n_fp_blk]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1672)))
                  (s:armstate))
               (val (read (memory :> bytes32 (word_add conn (word 1680))) s))
    = (hd:int64,hs:num)`]) THEN
  FIRST_X_ASSUM(fun th ->
    if rkt_head_is "s2n_rkt_zc" (concl th) &&
       rkt_has_const "s2n_fp_foreign" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_fp_foreign;
                                          S2N_RKT_ZC_APPEND] th))
    else NO_TAC) THEN
  SUBGOAL_THEN
   `nonoverlapping (hd:int64,hs:num)
      (read (memory :> bytes64 (word_add conn (word 8))) (s:armstate),552)`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_disj(concl th) && (try aconv (lhand(concl th)) `hs:num = 0`
                                with Failure _ -> false)
      then DISJ_CASES_THEN2
             (fun h0 -> MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
                        DISJ1_TAC THEN ACCEPT_TAC h0) ACCEPT_TAC th
      else NO_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[s2n_rkt_pkg; s2n_rkt_pkgc; ALL] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN S2N_RKT_PKG_TAC);;


let S2N_RKT_PKG_FACTS =
  fun th ->
    CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (REWRITE_RULE[s2n_rkt_pkg; s2n_rkt_pkgc; ALL; S2N_WORD_ADD_NEST] th));;


(* ========================================================================= *)
(* The read sets that follow pointers of the connection                      *)
(* ========================================================================= *)

let S2N_RKT_PTR_TAC : tactic =
  fun (asl,w) ->
    let ex = rand w in
    let r = rand(rand(rator ex)) in
    let (a,_) = dest_pair r in
    let (p,_) = dest_binop `word_add:int64->int64->int64` a in
    let fact = find (fun (_,th) ->
      let c = concl th in
      (is_disj c && (try lhand(lhand c) = p with Failure _ -> false)) ||
      (try (let (m,_) = dest_comb c in
            let (mm,x) = dest_comb m in
            fst(dest_const mm) = "MEM" && (fst(dest_pair x) = p)) with _ ->
              false))
      asl in
    let c = concl(snd fact) in
    let mem = if is_disj c then rand c else c in
    let sz = snd(dest_pair(rand(rator mem))) in
    (DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_PTR_FIELD THEN EXISTS_TAC sz THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV) (asl,w);;


let S2N_RKT_FIELDS_PTR_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_RKT_ZC_NIL; S2N_RKT_ZC_CONS; S2N_RKT_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_CONN THEN
         CONV_TAC NUM_REDUCE_CONV;
         S2N_RKT_PTR_TAC];;


let S2N_RKT_ZC_FPL_REL_REC = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkt_pkgc conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_rel_rec conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS) THEN
  S2N_RKT_FIELDS_PTR_TAC [s2n_fpl_rel_rec]);;


let S2N_RKT_ATOM_TAC : tactic =
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_CONN THEN
         FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ASM_ARITH_TAC];
         S2N_RKT_PTR_TAC;
         S2N_RKT_KNOWN_ATOM_TAC];;


let S2N_RKT_LIST_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_RKT_ZC_NIL; S2N_RKT_ZC_CONS; S2N_RKT_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN S2N_RKT_ATOM_TAC;;


let S2N_RKT_ZC_FPL_AEAD = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0 (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms0 conn L s /\
     s2n_rkt_pkgc conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_aead ka kl conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS) THEN
  S2N_RKT_LIST_TAC [s2n_fpl_aead; s2n_fpl_aead_c]);;


let S2N_RKT_ZC_FPL_INT_OUT = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkt_pkgc conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_int_out conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS) THEN
  S2N_RKT_LIST_TAC [s2n_fpl_int_out; s2n_fp_stuffer]);;


let S2N_RKT_ZC_FPL_SECRETS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) ms.
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_secrets conn ms)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `tls_ms_suite ms` S2N_HL_LE) THEN DISCH_TAC THEN
  S2N_RKT_LIST_TAC [s2n_fpl_secrets; s2n_tls13_secret_slot_gcc13_O2]);;


let S2N_RKT_ZC_SUBLIST = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) F R.
     s2n_rkt_zc pc ka kl io iol conn L F /\ ALL (\r. MEM r F) R
     ==> s2n_rkt_zc pc ka kl io iol conn L R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkt_zc; GSYM ALL_MEM] THEN MESON_TAC[]);;


let S2N_RKT_ZC_MEM = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (R:(int64#num)list) (b:int64#num) (r:int64#num).
     s2n_rkt_zc pc ka kl io iol conn L R /\ MEM b R /\ contained r b
     ==> SND r = 0 \/ EX (contained r)
                          (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkt_zc; GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_RKT_ZC_SUB THEN EXISTS_TAC `b:int64#num` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[]]);;


let S2N_RKT_ZC_MEM2 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (R:(int64#num)list) (c:int64) (m:num) (a:int64) (n:num).
     s2n_rkt_zc pc ka kl io iol conn L R /\ MEM (c,m) R /\
     contained (a,n) (c,m)
     ==> n = 0 \/ EX (contained (a,n))
                       (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`;
                `R:(int64#num)list`; `(c:int64,m:num)`; `(a:int64,n:num)`]
               S2N_RKT_ZC_MEM) THEN
  ASM_REWRITE_TAC[SND]);;


let S2N_RKT_HEAP_TAC (defs:thm list) : tactic =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS) THEN
  REWRITE_TAC (defs @ [S2N_RKT_ZC_NIL; S2N_RKT_ZC_CONS; S2N_RKT_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_RKT_ATOM_TAC];;


let S2N_RKT_ZC_FPL_CFG_REL = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_cfg_rel ka kl cfg conn s)`,
  REPEAT GEN_TAC THEN
  S2N_RKT_HEAP_TAC [s2n_fpl_cfg_rel; s2n_fpl_cfg_rel_c]);;


let S2N_RKT_ZC_FPL_MAP = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_map conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS) THEN
  REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_RKT_ZC_APPEND;
              S2N_RKT_ZC_CONS; S2N_RKT_ZC_NIL] THEN
  CONJ_TAC THENL
   [S2N_RKT_ATOM_TAC;
    MATCH_MP_TAC S2N_RKT_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]]);;


let S2N_RKT_ZC_FPL_SUITE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkt_pkgc conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_suite conn s)`,
  REPEAT GEN_TAC THEN
  S2N_RKT_HEAP_TAC [s2n_fpl_suite; s2n_fpl_roots; s2n_fpl_pol;
                    s2n_fpl_polbase]);;


let S2N_RKT_ZC_FPL_CHOICE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkt_pkgc conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_choice ms conn s)`,
  REPEAT GEN_TAC THEN
  S2N_RKT_HEAP_TAC [s2n_fpl_choice; s2n_fpl_roots; s2n_fp_default_certs;
                    MAP]);;


let S2N_RKT_ZC_FPL_KEX = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_kex ka kl conn s)`,
  REPEAT GEN_TAC THEN S2N_RKT_HEAP_TAC [s2n_fpl_kex]);;


(* ========================================================================= *)
(* Ranges inside the blobs of the stuffers                                   *)
(* ========================================================================= *)

let S2N_RKT_ZC_RANGE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (d:int64) size rc wc.
     rc <= wc /\ wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_rkt_blk_ok conn L d size
     ==> wc - rc = 0 \/
         EX (contained (word_add d (word rc),wc - rc))
            (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkt_blk_ok] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `size = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    DISJ1_TAC THEN ASM_ARITH_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_LIVE THEN
    EXISTS_TAC `(d:int64,size:num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2 EXP 32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]]);;


let S2N_RKT_ZC_RANGE_OFF = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (d:int64) size k rc wc.
     rc <= wc /\ k + wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_rkt_blk_ok conn L d size
     ==> wc - rc = 0 \/
         EX (contained (word_add d (word (k + rc)),wc - rc))
            (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `d:int64`;
                `size:num`; `k + rc`; `k + wc`] S2N_RKT_ZC_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k + wc) - (k + rc) = wc - rc` SUBST1_TAC THENL
   [ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;


let S2N_RKT_FACTS_TAC : tactic =
  DISCH_THEN(fun th ->
    let (hp,bf,pk) = (match CONJUNCTS th with
      hp::bf::pk::_ -> (hp,bf,pk) | _ -> failwith "S2N_RKT_FACTS_TAC") in
    let shape = find (negw_has_head "s2n_int_shape")
                  (CONJUNCTS (REWRITE_RULE[s2n_int_heap] hp)) in
    let shf = CONJUNCTS (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF;
                                      LET_END_DEF; S2N_WORD_ADD_NEST] shape) in
    let pkf = S2N_RKT_PKG_FACTS pk in
    let bfs = CONJUNCTS (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL;
                           LET_DEF; LET_END_DEF; S2N_WORD_ADD_NEST] bf) in
    let eq5 = find (fun t -> try (rand(concl t) = `word 5:int32`) with _ ->
      false) shf in
    let v5 = CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
               (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
                  (AP_TERM `val:int32->num` eq5)) in
    MAP_EVERY ASSUME_TAC (v5 :: shf @ pkf @ bfs)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;


let S2N_RKT_RANGE_ATOM_TAC : tactic =
  fun (asl,w) ->
    let ex = rand w in
    let r = rand(rand(rator ex)) in
    let (a,_) = dest_pair r in
    let (d,_) = dest_binop `word_add:int64->int64->int64` a in
    let off = Num.int_of_num(dest_numeral(find_term is_numeral d)) in
    let rd32 ofs = parse_term ("val(read (memory :> bytes32 (word_add conn " ^
                             "(word " ^ string_of_int ofs ^ "))) s)") in
    (MATCH_MP_TAC S2N_RKT_ZC_RANGE THEN EXISTS_TAC (rd32 (off + 8)) THEN
     REPEAT CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (rd32 (off + 32)) THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[S2N_RD32_LT];
       REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
       FIRST [FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                    FIRST_ASSUM ACCEPT_TAC)]]) (asl,w);;


let S2N_RKT_ATOM2_TAC : tactic =
  FIRST [(DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_CONN THEN
          FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
                 FIRST_ASSUM(fun th -> MP_TAC th THEN ARITH_TAC)]) THEN NO_TAC;
         S2N_RKT_PTR_TAC THEN NO_TAC;
         S2N_RKT_KNOWN_ATOM_TAC THEN NO_TAC];;


let S2N_RKT_ZC_RANGE0 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (d:int64) size wc.
     wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_rkt_blk_ok conn L d size
     ==> wc = 0 \/
         EX (contained (d,wc)) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `d:int64`;
                `size:num`; `0`; `wc:num`] S2N_RKT_ZC_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    REWRITE_TAC[WORD_ADD_0; SUB_0]]);;


let S2N_RKT_ZC_FPL_OUT = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms
    (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_out conn s)`,
  REPEAT GEN_TAC THEN S2N_RKT_FACTS_TAC THEN
  REWRITE_TAC[s2n_fpl_out; S2N_RKT_ZC_NIL; S2N_RKT_ZC_CONS;
              S2N_RKT_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_RKT_ATOM2_TAC; S2N_RKT_RANGE_ATOM_TAC]);;


(* ========================================================================= *)
(* The session id, the certificates, the policy                              *)
(* ========================================================================= *)

let S2N_RKT_ZC_FPL_SID = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (ms:(byte list)list)
    (s:armstate).
     s2n_int_sid conn ms s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_sid conn ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ch:tls_client_hello`
    ASSUME_TAC) (ISPEC `tls_ms_ch ms` (cases "option")) THENL
   [ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_RKT_ZC_CONS;
                    S2N_RKT_ZC_NIL] THEN
    S2N_RKT_ATOM_TAC;
    ASM_CASES_TAC `ms:(byte list)list = []` THENL
     [UNDISCH_TAC `tls_ms_ch ms = SOME (ch:tls_client_hello)` THEN
      ASM_REWRITE_TAC[tls_ms_ch; tls_last_dec; distinctness "option"];
      UNDISCH_TAC `s2n_int_sid conn ms (s:armstate)` THEN
      ASM_REWRITE_TAC[s2n_int_sid; tls_opt_all] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_RKT_ZC_CONS;
                      S2N_RKT_ZC_NIL] THEN
      CONJ_TAC THENL
       [S2N_RKT_ATOM_TAC;
        DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_CONN THEN
        DISJ1_TAC THEN
        MP_TAC(SPECL [`word_add (conn:int64) (word
          s2n_connection__session_id_len)`;
                      `s:armstate`] S2N_RD8_LT) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC]]]);;


let S2N_RKT_ZC_ITLIST = prove
 (`!(f:A->(int64#num)list) pc ka kl io iol (conn:int64)
    (L:(int64#num)list) (l:A list).
     (!p. MEM p l ==> s2n_rkt_zc pc ka kl io iol conn L (f p))
     ==> s2n_rkt_zc pc ka kl io iol conn L
           (ITLIST (\x acc. APPEND (f x) acc) l ([]:(int64#num)list))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST; S2N_RKT_ZC_NIL] THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_RKT_ZC_APPEND] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[]]);;


let S2N_RKT_ZC_MAP_LIST = prove
 (`!(f:A->int64#num) pc ka kl io iol (conn:int64)
    (L:(int64#num)list) (l:A list).
     (!p. MEM p l
          ==> SND (f p) = 0 \/
              EX (contained (f p))
                 (s2n_rkt_zone pc ka kl io iol conn L))
     ==> s2n_rkt_zc pc ka kl io iol conn L (MAP f l)`,
  GEN_TAC THEN REPEAT GEN_TAC THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; MAP; S2N_RKT_ZC_NIL] THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_RKT_ZC_CONS] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[]]);;


let S2N_RKT_ZC_FPL_CFGOK_CERTS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv
    (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> s2n_rkt_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_cfgok_certs conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS) THEN
  REWRITE_TAC[s2n_fpl_cfgok_certs; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
    `\p:num#int64. s2n_cfgok_cert_fields p (s:armstate)`
    S2N_RKT_ZC_ITLIST)) THEN
  X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
               S2N_CFG_REL_CERT_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_cfgok_cert_fields; LET_DEF; LET_END_DEF; S2N_RKT_ZC_CONS;
              S2N_RKT_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_RKT_ZC_MEM2 THEN
  EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
  FIRST
   [EXISTS_TAC `SND (p:num#int64)` THEN
    EXISTS_TAC `(s2n_cert_chain_and_key_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV THEN
    NO_TAC;
    EXISTS_TAC `read (memory :> bytes64
                  (word_add (SND (p:num#int64))
                    (word s2n_cert_chain_and_key__private_key)))
                (s:armstate)` THEN
    EXISTS_TAC `48` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV]);;


let S2N_RKT_ZC_FPL_CFG_OK = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv
    (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> s2n_rkt_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_cfg_ok pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_rkt_zc pc ka kl io iol (conn:int64) (L:(int64#num)list)
      (s2n_fpl_cfgok_certs conn (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `cfg:tls_cfg`; `ms:(byte list)list`;
                  `pkv:num->int64->num option`; `s:armstate`]
                 S2N_RKT_ZC_FPL_CFGOK_CERTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS o
    check (fun th -> rkt_head_is "s2n_rkt_pkg" (concl th))) THEN
  REWRITE_TAC[s2n_fpl_cfg_ok; s2n_fpl_cfgok_c; s2n_fpl_pol; s2n_fpl_polbase;
              s2n_fpl_env; S2N_RKT_ZC_NIL; S2N_RKT_ZC_CONS; S2N_RKT_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_RKT_ATOM_TAC]);;


let S2N_RKT_ZC_NULL_REGION = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) n.
     n <= 4096
     ==> n = 0 \/
         EX (contained (word 0:int64,n))
            (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT STRIP_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_KNOWN THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
   [REWRITE_TAC[s2n_rkt_known; MEM];
    MP_TAC(ISPECL [`word 0:int64`; `0`; `n:num`; `4096`]
                  S2N_NEGW_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC]]);;


let S2N_RKT_ZC_CURVE_PTR = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0
    (s:armstate) (p:int64) (j:num).
     s2n_rkt_pkg pc ka kl io iol cfg ms0 conn L s /\
     (p = word 0 \/
      j < LENGTH (s2n_pol_curve_list conn s) /\
      p = EL j (s2n_pol_curve_list conn s))
     ==> 2 = 0 \/
         EX (contained (p,2)) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC S2N_RKT_ZC_NULL_REGION THEN
    ARITH_TAC;
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC S2N_RKT_ZC_NULL_REGION THEN ARITH_TAC;
      FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS o
        check (fun th -> rkt_head_is "s2n_rkt_pkg" (concl th))) THEN
      SUBGOAL_THEN `MEM (p:int64) (s2n_pol_curve_list (conn:int64)
                                                    (s:armstate))`
        ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if (try lhs(concl th) = `p:int64` with Failure _ -> false)
        then ALL_TAC else NO_TAC) THEN
      SUBGOAL_THEN `MEM (p:int64,8) (s2n_pol_regions (conn:int64)
                                                      (s:armstate))`
        ASSUME_TAC THENL
       [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `p:int64`]
                     S2N_POL_CURVE_MEM_REGIONS) THEN
        ASM_REWRITE_TAC[s2n_fp_blk];
        ALL_TAC] THEN
      MATCH_MP_TAC S2N_RKT_ZC_MEM2 THEN
      EXISTS_TAC `s2n_pol_regions (conn:int64) (s:armstate)` THEN
      EXISTS_TAC `p:int64` THEN EXISTS_TAC `8` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL [`p:int64`; `0`; `2`; `8`] S2N_NEGW_CONTAINED_OFF) THEN
        REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC]]]]);;


let rkt_fresh_curve_tac : tactic =
  FIRST (map (fun j ->
    MATCH_MP_TAC S2N_RKT_ZC_CURVE_PTR THEN
    MAP_EVERY EXISTS_TAC [`cfg:tls_cfg`; `ms0:(byte list)list`;
                          `s:armstate`; mk_small_numeral j] THEN
    ASM_REWRITE_TAC[] THEN NO_TAC) [0;1;2;3]);;


let S2N_RKT_LIVE_ATOM_TAC (blk:term) : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_LIVE THEN EXISTS_TAC blk THEN
  REWRITE_TAC[CONTAINED_REFL; PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;


let S2N_RKT_ZC_FPL_HASHES = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0
    mds mdr P ms fl (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms0 conn L s /\
     s2n_rkt_pkgc conn L s /\
     s2n_int_hashes pc mds mdr ka kl P conn ms fl s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_hashes pc ka kl conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC(S2N_RKT_PKG_FACTS
    (CONJ (ASSUME `s2n_rkt_pkg pc ka kl io iol (cfg:tls_cfg)
               (ms0:(byte list)list) (conn:int64)
               (L:(int64#num)list) (s:armstate)`)
          (ASSUME `s2n_rkt_pkgc (conn:int64) (L:(int64#num)list)
                     (s:armstate)`))) THEN
  SUBGOAL_THEN `~(read (memory :> bytes64 (word_add conn (word 1912)))
                    (s:armstate) = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_hashes" th then
       ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_int_hashes; LET_DEF;
                                         LET_END_DEF] th))
       else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (read (memory :> bytes64 (word_add conn (word 1912)))
                       (s:armstate),496) (L:(int64#num)list)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
        can (find_term (fun t -> t = `1912`)) (concl th) then
        DISJ_CASES_THEN2
          (fun h0 -> FIRST_X_ASSUM(fun nz -> CONTR_TAC(MP (NOT_ELIM nz) h0)))
          ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[s2n_fpl_hashes; s2n_fpl_hashes_c; s2n_fpl_roots;
              S2N_RKT_ZC_APPEND; S2N_RKT_ZC_CONS; S2N_RKT_ZC_NIL;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         S2N_RKT_LIVE_ATOM_TAC
           `(read (memory :> bytes64 (word_add conn (word 1912)))
               (s:armstate),496)` THEN NO_TAC;
         S2N_RKT_ATOM_TAC]);;


(* ========================================================================= *)
(* The window is apart from the zone                                         *)
(* ========================================================================= *)

(* every piece of the connection is inside the connection *)
let S2N_RKT_CPIECES_IN = prove
 (`!(conn:int64). ALL (\p. contained p (conn,s2n_connection_size))
                      (s2n_rkt_cpieces conn)`,
  GEN_TAC THEN REWRITE_TAC[s2n_rkt_cpieces; ALL] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
         CONV_TAC NUM_REDUCE_CONV]);;


let S2N_RKT_ZONE_APART_GEN2 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (w:int64#num).
     ALL (nonoverlapping w) (s2n_rkt_cpieces conn) /\
     ALL (nonoverlapping w) (s2n_rkt_known pc ka kl io iol) /\
     ALL (nonoverlapping w)
         (FILTER (\b. ~(b = (conn,s2n_connection_size))) L)
     ==> ALL (nonoverlapping w) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkt_zone; ALL_APPEND] THEN
  CONV_TAC TAUT);;


(* a region apart from the connection *)
let S2N_RKT_ZONE_APART_GEN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (w:int64#num).
     nonoverlapping w (conn,s2n_connection_size) /\
     ALL (nonoverlapping w) (s2n_rkt_known pc ka kl io iol) /\
     ALL (nonoverlapping w)
         (FILTER (\b. ~(b = (conn,s2n_connection_size))) L)
     ==> ALL (nonoverlapping w) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_RKT_ZONE_APART_GEN2 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `conn:int64` S2N_RKT_CPIECES_IN) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `p:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
  ASM_REWRITE_TAC[]);;



let S2N_RKT_ALL_FILTER_SUB = prove
 (`!(P:int64#num->bool) (live:H->(int64#num)list) (h:H) (bh:int64#num)
    (conn:int64).
     ALL P (FILTER (\b. ~(b = (conn,s2n_connection_size))) (live h))
     ==> ALL P (FILTER (\b. ~(b = (conn,s2n_connection_size)))
                  (FILTER (\b. ~(b = bh)) (live h)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  MESON_TAC[]);;


(* the first piece of the connection against a region of the rest *)
let S2N_RKT_NONOV_C0 = prove
 (`!(conn:int64) c q m. c <= q /\ q + m <= 4280
     ==> nonoverlapping (word_add conn (word q),m) (conn,c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `q:num`; `m:num`; `0`; `c:num`]
               S2N_NONOV_OFFSETS) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISJ2_TAC THEN ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let s2n_rkt_holes = new_definition
 `s2n_rkt_holes (conn:int64) : (int64#num)list =
    [word_add conn (word 1624),5;
     word_add conn (word 1656),13;
     word_add conn (word 1696),8;
     word_add conn (word 1708),1;
     word_add conn (word 1712),40;
     word_add conn (word 1792),4;
     word_add conn (word 1808),2;
     word_add conn (word 1840),13;
     word_add conn (word 1860),8;
     word_add conn (word 2120),8]`;;


let S2N_RKT_HOLES_APART = prove
 (`!(conn:int64).
     ALL (\h. ALL (nonoverlapping h) (s2n_rkt_cpieces conn))
         (s2n_rkt_holes conn)`,
  GEN_TAC THEN REWRITE_TAC[s2n_rkt_holes; s2n_rkt_cpieces; ALL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_RKT_NONOV_C0 THEN CONV_TAC NUM_REDUCE_CONV;
         MATCH_MP_TAC S2N_NONOV_OFFSETS THEN CONV_TAC NUM_REDUCE_CONV]);;


let S2N_RKT_HOLES_IN = prove
 (`!(conn:int64). ALL (\h. contained h (conn,s2n_connection_size))
                      (s2n_rkt_holes conn)`,
  GEN_TAC THEN REWRITE_TAC[s2n_rkt_holes; ALL] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV);;


(* a region inside the connection and apart from its pieces is apart from *)
(* the zone                                                                 *)
let S2N_RKT_ZF_IN_CONN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (r:int64#num).
     contained r (conn,s2n_connection_size) /\
     ALL (nonoverlapping r) (s2n_rkt_cpieces conn) /\
     ALL (\x. nonoverlapping x (conn,s2n_connection_size))
         (s2n_rkt_known pc ka kl io iol) /\
     ALL (\x. nonoverlapping x (conn,s2n_connection_size))
         (FILTER (\b. ~(b = (conn,s2n_connection_size))) L)
     ==> ALL (nonoverlapping r) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_RKT_ZONE_APART_GEN2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
        (s2n_rkt_known pc ka kl io iol)`;
    UNDISCH_TAC `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
        (FILTER (\b. ~(b = (conn:int64,s2n_connection_size))) L)`] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
  ASM_REWRITE_TAC[]);;


let S2N_RKT_ZF_HOLES = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     ALL (\x. nonoverlapping x (conn,s2n_connection_size))
         (s2n_rkt_known pc ka kl io iol) /\
     ALL (\x. nonoverlapping x (conn,s2n_connection_size))
         (FILTER (\b. ~(b = (conn,s2n_connection_size))) L)
     ==> ALL (\h. ALL (nonoverlapping h)
                       (s2n_rkt_zone pc ka kl io iol conn L))
             (s2n_rkt_holes conn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJ (SPEC `conn:int64` S2N_RKT_HOLES_IN)
              (SPEC `conn:int64` S2N_RKT_HOLES_APART)) THEN
  REWRITE_TAC[GSYM ALL_CONJ_LIST] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  BETA_TAC THEN MATCH_MP_TAC S2N_RKT_ZF_IN_CONN THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[]);;


let S2N_RKT_ZF_B = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num) m.
     PAIRWISE nonoverlapping (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     MEM (hd,hs) (live h) /\ ~(hd = conn) /\ m <= hs /\ hs < 2 EXP 64 /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkt_known pc ka kl io iol))
         (live h)
     ==> ALL (nonoverlapping (hd,m))
           (s2n_rkt_zone pc ka kl io iol conn
              (FILTER (\b. ~(b = (hd,hs))) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `contained (hd:int64,m) (hd:int64,hs:num)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (hd:int64,hs:num) (conn:int64,
                  s2n_connection_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_RKT_ZONE_APART_GEN THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(hd:int64,hs:num)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC S2N_ALL_NONOV_R THEN
    EXISTS_TAC `(hd:int64,hs:num)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("ALL",_),_),_))),_)
          -> true | _ -> false)) THEN
    DISCH_THEN(MP_TAC o SPEC `(hd:int64,hs:num)`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ALL_MEM];
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
    X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(hd:int64,hs:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;


(* a window apart from the regions of the allocator and from the known     *)
(* regions is apart from the zone                                            *)
let S2N_RKT_ZF_WIN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (regions:(int64#num)list) (w:int64#num).
     MEM (conn,s2n_connection_size) (live h) /\
     (!b. MEM b L ==> MEM b (live h)) /\
     ALL (nonoverlapping w) regions /\
     ALL (\b. EX (contained b) regions) (live h) /\
     ALL (nonoverlapping w) (s2n_rkt_known pc ka kl io iol)
     ==> ALL (nonoverlapping w) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_RKT_ZONE_APART_GEN THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),_)
        -> true | _ -> false)) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(conn:int64,s2n_connection_size)`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
    X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN
    ANTS_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                    DISCH_THEN ACCEPT_TAC]]);;


(* two non-empty live blocks at the same address are the same block *)
let S2N_RKT_SAME_BASE = prove
 (`!(live:H->(int64#num)list) (h:H) (d:int64) m n.
     PAIRWISE nonoverlapping (live h) /\
     MEM (d,m) (live h) /\ MEM (d,n) (live h) /\ ~(m = 0) /\ ~(n = 0) /\
     m < 2 EXP 64 /\ n < 2 EXP 64
     ==> m = n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m:num = n` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(live:H->(int64#num)list) h`; `(d:int64,m:num)`;
                `(d:int64,n:num)`] S2N_NEGW_PAIRWISE_NONOV) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `contained (d:int64,1) (d:int64,m:num)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `contained (d:int64,1) (d:int64,n:num)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (d:int64,1) (d:int64,n:num)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(d:int64,m:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(d:int64,1)`; `(d:int64,n:num)`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ASM_REWRITE_TAC[SND] THEN ARITH_TAC);;


(* the facts of the environment that the window of the read needs *)
let S2N_RKT_ENV_FACTS2_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let hyp = mk_conj(env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  let wf w = parse_term
    ("ALL (nonoverlapping (" ^ w ^ ")) (regions:(int64#num)list) /\\ \
      ALL (nonoverlapping (" ^ w ^ ")) (s2n_rkt_known pc ka kl io iol)") in
  let concl_ = list_mk_conj
   ([`PAIRWISE nonoverlapping ((live:H->(int64#num)list) h)`;
     `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
               (s2n_rkt_known pc ka kl io iol)`;
     `ALL (\b. ALL (\x. nonoverlapping x b)
                    (s2n_rkt_known pc ka kl io iol))
          ((live:H->(int64#num)list) h)`;
     `ALL (\b. EX (contained b) (regions:(int64#num)list))
                 ((live:H->(int64#num)list) h)`;
     `ALL (\k. ALL (nonoverlapping k) (regions:(int64#num)list))
          (s2n_rkt_known pc ka kl io iol)`] @
    map wf ["word_sub (stackpointer:int64) (word(sk + n)),sk + n";
            "tlsb:int64,libs2n_tls_size"; "eloc:int64,4"]) in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let S2N_RKT_ENV_FACTS2 = prove(S2N_RKT_ENV_FACTS2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  negw_env_facts_tac THEN
  (SUBGOAL_THEN `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_ALL_CONTAINED THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h)`
     ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_PAIRWISE THEN
     MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `EX (contained (conn:int64,s2n_connection_size))
                    (regions:(int64#num)list)` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       `(conn:int64,s2n_connection_size)`] S2N_NEGW_LIVE_CONTAINED) THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (REWRITE_TAC[s2n_rkt_known; ALL] THEN REPEAT CONJ_TAC THEN
     FIRST [negw_acc_tac;
            MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
            EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]])
    THEN NO_TAC;
    UNDISCH_TAC `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN
    REWRITE_TAC[s2n_rkt_known; ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;


let S2N_RKT_CONTAINED_REFL = prove
 (`!b:int64#num. contained b b`,
  REWRITE_TAC[FORALL_PAIR_THM; CONTAINED_REFL]);;


(* ========================================================================= *)
(* The block of buffer_in in the invariant: the owned region (data,size)     *)
(* and the live block (data,allocated) are the same block                    *)
(* ========================================================================= *)

let s2n_rkt_rd_t (w:string) (off:int) : term =
  parse_term ("read (memory :> bytes" ^ w ^
              " (word_add (conn:int64) (word " ^ string_of_int off ^
              "))) (s:armstate)");;


let s2n_rkt_unfold_tac (name:string) (defs:thm list) : tactic =
  FIRST_ASSUM(fun th ->
    if negw_has_head name th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE (defs @ [ALL; LET_DEF; LET_END_DEF;
                                     S2N_WORD_ADD_NEST]) th)))
    else NO_TAC);;


let S2N_RKT_BB_FACTS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_blobs conn live h s /\ s2n_int_shape conn s /\
     ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s) /\
     PAIRWISE nonoverlapping (live h) /\
     ~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)
     ==> MEM (read (memory :> bytes64 (word_add conn (word 1672))) s,
              val(read (memory :> bytes32 (word_add conn (word 1680))) s))
             (live h) /\
         val(read (memory :> bytes32 (word_add conn (word 1684))) s) =
         val(read (memory :> bytes32 (word_add conn (word 1680))) s) /\
         16384 <= val(read (memory :> bytes32
                      (word_add conn (word 1680))) s)`,
  let t_sz = s2n_rkt_rd_t "32" 1680 and t_al = s2n_rkt_rd_t "32" 1684
  and t_dt = s2n_rkt_rd_t "64" 1672 in
  let t_sz = mk_comb(`val:int32->num`,t_sz)
  and t_al = mk_comb(`val:int32->num`,t_al) in
  let t_b0 = parse_term
    "bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1708)))
            (s:armstate))"
  and t_nn = parse_term
    "~(read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
         (s:armstate) = word 0)"
  and t_live = parse_term "(live:H->(int64#num)list) (h:H)" in
  let memt = `MEM:int64#num->(int64#num)list->bool` in
  let t_memsz = mk_comb(mk_comb(memt,mk_pair(t_dt,t_sz)),t_live)
  and t_memal = mk_comb(mk_comb(memt,mk_pair(t_dt,t_al)),t_live) in
  let le = `(<=):num->num->bool` in
  let t_16k = mk_comb(mk_comb(le,`16384`),t_sz)
  and t_sa = mk_comb(mk_comb(le,t_sz),t_al) in
  let t_szlt = parse_term
    "val(read (memory :> bytes32 (word_add (conn:int64) (word 1680)))
            (s:armstate)) < 2 EXP 64"
  and t_allt = parse_term
    "val(read (memory :> bytes32 (word_add (conn:int64) (word 1684)))
            (s:armstate)) < 2 EXP 64"
  and t_eq = mk_eq(t_al,t_sz) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  s2n_rkt_unfold_tac "s2n_int_shape" [s2n_int_shape] THEN
  s2n_rkt_unfold_tac "s2n_int_blobs" [s2n_int_blobs] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "ALL" th &&
       can (find_term (fun t -> try fst(dest_const t) = "s2n_owned"
                                with Failure _ -> false)) (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[s2n_owned; ALL; LET_DEF; LET_END_DEF;
                            S2N_WORD_ADD_NEST] th)))
    else NO_TAC) THEN
  SUBGOAL_THEN t_16k ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN t_memsz ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_disj(concl th) &&
         can (find_term (fun t -> t = `1708`)) (concl th) &&
         can (find_term (fun t -> try fst(dest_const t) = "SND"
                                  with Failure _ -> false)) (concl th)
      then MP_TAC(REWRITE_RULE[s2n_fp_blk; SND; ASSUME t_b0; ASSUME t_nn] th)
      else NO_TAC) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun h0 -> MP_TAC h0) ACCEPT_TAC) THEN
    UNDISCH_TAC t_16k THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN t_memal ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MP (CONJUNCT2(CONJUNCT2(MP th (ASSUME t_b0))))
                    (ASSUME t_nn)));
    ALL_TAC] THEN
  SUBGOAL_THEN t_sa ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(MP th (ASSUME t_b0))));
    ALL_TAC] THEN
  SUBGOAL_THEN t_szlt ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word 1680)`; `s:armstate`]
                 S2N_RD32_LT) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN t_allt ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word 1684)`; `s:armstate`]
                 S2N_RD32_LT) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN t_eq ASSUME_TAC THENL
   [MP_TAC(SPECL [`(live:H->(int64#num)list)`; `h:H`; t_dt; t_sz; t_al]
                 S2N_RKT_SAME_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MAP_EVERY UNDISCH_TAC [t_16k; t_sa] THEN ARITH_TAC;
      ALL_TAC] THEN
    MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [t_16k; t_sa] THEN ARITH_TAC);;


(* ========================================================================= *)
(* The block of buffer_in (or its absence) from the heap part of the         *)
(* invariant                                                                 *)
(* ========================================================================= *)

let S2N_RKT_HEAP_CONN = prove
 (`!pc cfg ms (conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> MEM (conn,s2n_connection_size) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if rkt_is_all (concl th) && rkt_has_const "s2n_owned" (concl th) &&
       rkt_has_const "MEM" (concl th) && rkt_has_const "SND" (concl th) &&
       not (rkt_has_const "nonoverlapping" (concl th))
    then MP_TAC(REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL] th)
    else NO_TAC) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ARITH_EQ]);;


let S2N_RKT_BB_ALL = prove
 (`!pc cfg ms (conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate)
    (hd:int64) (hs:num).
     s2n_int_heap pc cfg conn live h ms s /\
     PAIRWISE nonoverlapping (live h) /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1680))) s) = hs
     ==> val(read (memory :> bytes32 (word_add conn (word 1684))) s) = hs /\
         (hd = word 0 ==> hs = 0) /\
         (hs = 0 \/ MEM (hd,hs) (live h) /\ ~(hd = conn) /\ hs < 2 EXP 64)`,
  let t_b0 = parse_term
    "bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1708)))
            (s:armstate))"
  and t_d0 = parse_term
    "read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
          (s:armstate) = word 0"
  and t_s0 = parse_term
    "read (memory :> bytes32 (word_add (conn:int64) (word 1680)))
          (s:armstate) = word 0"
  and t_16k = parse_term
    "16384 <= val(read (memory :> bytes32 (word_add (conn:int64) (word 1680)))
                  (s:armstate))"
  and t_nn = parse_term
    "~(read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
          (s:armstate) = word 0)"
  and t_vs = parse_term
    "val(read (memory :> bytes32 (word_add (conn:int64) (word 1680)))
          (s:armstate)) = hs"
  and t_dd = parse_term
    "read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
          (s:armstate) = hd"
  and t_mem = parse_term
    "MEM (read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
              (s:armstate),
         val(read (memory :> bytes32 (word_add conn (word 1680))) s))
        ((live:H->(int64#num)list) (h:H))"
  and t_eq = parse_term
    "val(read (memory :> bytes32 (word_add (conn:int64) (word 1684)))
          (s:armstate)) =
     val(read (memory :> bytes32 (word_add conn (word 1680))) s)" in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th
    then MP_TAC(MATCH_MP S2N_RKT_HEAP_CONN th) else NO_TAC) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th))
    else NO_TAC) THEN
  s2n_rkt_unfold_tac "s2n_int_shape" [s2n_int_shape] THEN
  s2n_rkt_unfold_tac "s2n_int_blobs" [s2n_int_blobs] THEN
  ASM_CASES_TAC `hd:int64 = word 0` THENL
   [SUBGOAL_THEN t_d0 ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN t_s0 ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(MP th (ASSUME t_d0))); ALL_TAC] THEN
    SUBGOAL_THEN `hs:num = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[VAL_WORD_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MP (CONJUNCT1(CONJUNCT2(MP th (ASSUME t_b0))))
                    (ASSUME t_d0)));
    ALL_TAC] THEN
  SUBGOAL_THEN t_nn ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `s:armstate`] S2N_RKT_BB_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `16384 <= hs` ASSUME_TAC THENL
   [MP_TAC(ASSUME t_16k) THEN REWRITE_TAC[ASSUME t_vs]; ALL_TAC] THEN
  SUBGOAL_THEN `hs < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word 1680)`; `s:armstate`]
                 S2N_RD32_LT) THEN REWRITE_TAC[ASSUME t_vs] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (hd:int64,hs:num) ((live:H->(int64#num)list) (h:H))`
    ASSUME_TAC THENL
   [MP_TAC(ASSUME t_mem) THEN REWRITE_TAC[ASSUME t_dd; ASSUME t_vs];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(hd:int64 = conn)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`live:H->(int64#num)list`; `h:H`; `conn:int64`; `hs:num`;
                  `4280`] S2N_RKT_SAME_BASE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `16384 <= hs` THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ASSUME t_eq) THEN REWRITE_TAC[ASSUME t_vs];
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Agreement of two states that agree outside W: the regions of a list in    *)
(* the zone, when W is apart from the zone.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RKT_ZC_AGREE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (W:(int64#num)list)
    (R:(int64#num)list) (s:armstate) (s':armstate).
     s2n_rkt_zf pc ka kl io iol conn L W /\
     s2n_rkt_zc pc ka kl io iol conn L R /\
     s2n_negw_agree W s s'
     ==> s2n_agree R s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkt_zf; s2n_rkt_zc; s2n_negw_agree] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_AGREE_OUTSIDE THEN
  EXISTS_TAC `W:(int64#num)list` THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_ZONE_ALL THEN
    EXISTS_TAC `s2n_rkt_zone pc ka kl io iol conn L` THEN
    ASM_REWRITE_TAC[]]);;

(* the lemma zf /\ agreement outside W /\ facts /\ P s ==> P s' for a part   *)
(* P with an agreement lemma and a classification lemma                      *)
let s2n_rkt_xf_build (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let (r,s,s') = xf_dest_agree agr in
  let (q',q,use_eq) =
    (match acon with
       Comb(Comb(Const("=",_),l),rr) -> (l,rr,true)
     | _ -> (acon, last aants, false)) in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let zf = list_mk_icomb "s2n_rkt_zf" (zargs @ [w]) in
  let agw = list_mk_icomb "s2n_negw_agree" [w; s; s'] in
  let ant = list_mk_conj ([zf; agw] @ zants1 @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and agw_th = el 1 facts in
  let zca = ISPECL (zargs @ [w; r; s; s']) S2N_RKT_ZC_AGREE in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th agw_th)) in
  let eq_th = MP a ag_th in
  let res = if use_eq then EQ_MP (SYM eq_th) (last facts)
            else MP eq_th (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

let s2n_rkt_xf_table : (string * thm) list ref = ref [];;

let S2N_RKT_XFER_ANY_TAC : tactic =
  fun (asl,w) ->
    let (h,_) = strip_comb w in
    let name = (try fst(dest_const h)
                with Failure _ -> failwith "S2N_RKT_XFER_ANY_TAC: head") in
    let xf = (try assoc name !s2n_rkt_xf_table
              with Failure _ ->
                failwith ("S2N_RKT_XFER_ANY_TAC: no lemma for " ^ name)) in
    S2N_XFER_TAC xf (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The regions of a sub-region of a block that is apart from the zone.       *)
(* ------------------------------------------------------------------------- *)

let S2N_RKT_ALL_SUB = prove
 (`!(r:int64#num) (b:int64#num) (Z:(int64#num)list).
     contained r b /\ ALL (nonoverlapping b) Z ==> ALL (nonoverlapping r) Z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (nonoverlapping (b:int64#num)) (Z:(int64#num)list)` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `z:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  BETA_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The parts that F's zone handled differently: the counters and pointers    *)
(* of s2n_int_misc (the read does not write wire_bytes_in here), the ties    *)
(* of the callbacks' region, s2n_int_fresh, the stored ClientHello.          *)
(* ------------------------------------------------------------------------- *)

let S2N_RKT_ZC_FPL_MISC = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_misc conn)`,
  REPEAT GEN_TAC THEN S2N_RKT_FIELDS_TAC [s2n_fpl_misc]);;

let S2N_RKT_ZC_FPL_IO = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_io io iol)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fpl_io; S2N_RKT_ZC_CONS; S2N_RKT_ZC_NIL] THEN
  S2N_RKT_KNOWN_ATOM_TAC);;


let S2N_RKT_ZC_FPL_FRESH = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0 ms
    (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms0 conn L s /\
     s2n_int_fresh conn ms s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_fresh conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC(S2N_RKT_PKG_FACTS
    (ASSUME `s2n_rkt_pkg pc ka kl io iol (cfg:tls_cfg)
               (ms0:(byte list)list) (conn:int64)
               (L:(int64#num)list) (s:armstate)`)) THEN
  MP_TAC(MATCH_MP S2N_FRESH_CURVE_PTRS
    (ASSUME `s2n_int_fresh (conn:int64) (ms:(byte list)list)
                           (s:armstate)`)) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_fresh; s2n_fpl_fresh_c; s2n_fpl_fresh_sni;
              s2n_fpl_fresh_curves; s2n_fpl_pol; s2n_fpl_polbase; MAP;
              S2N_RKT_ZC_NIL; S2N_RKT_ZC_CONS; S2N_RKT_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; rkt_fresh_curve_tac; S2N_RKT_ATOM_TAC]);;



let S2N_RKT_NOV_PAGE0 = prove
 (`!n. n < 2 EXP 64 /\ nonoverlapping (word 0:int64,4096) (word 0:int64,n)
       ==> n = 0`,
  GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(word 0:int64,1)`; `(word 0:int64,(n:num))`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  REWRITE_TAC[SND; ARITH_RULE `~(1 = 0)`] THEN
  SUBGOAL_THEN `contained (word 0:int64,1) (word 0:int64,n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]]);;



let S2N_RKT_BLK_REGION = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (d:int64) (n:num).
     n < 2 EXP 32 /\ MEM (d,n) (live h) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkt_known pc ka kl io iol))
         (live h) /\
     s2n_rkt_blk_ok conn L d n
     ==> n = 0 \/ EX (contained (d,n)) (s2n_rkt_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `s2n_rkt_blk_ok conn L (d:int64) (n:num)` THEN
  REWRITE_TAC[s2n_rkt_blk_ok] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [SUBGOAL_THEN `nonoverlapping (word 0:int64,4096) (d:int64,n:num)`
      ASSUME_TAC THENL
     [MP_TAC(SPEC `(d:int64,n:num)` (REWRITE_RULE[GSYM ALL_MEM]
        (ASSUME `ALL (\b. ALL (\x. nonoverlapping x b)
                              (s2n_rkt_known pc ka kl io iol))
                     ((live:H->(int64#num)list) (h:H))`))) THEN
      ASM_REWRITE_TAC[s2n_rkt_known; ALL] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(word 0:int64,4096)` o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> t = `4096`)) (concl th) &&
          can (find_term (fun t -> t = `MEM:int64#num->(int64#num)list->bool`))
              (concl th))) THEN
      REWRITE_TAC[MEM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> concl th = `d:int64 = word 0`)) THEN
    MP_TAC(SPEC `n:num` S2N_RKT_NOV_PAGE0) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
                    ALL_TAC] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    MATCH_MP_TAC S2N_RKT_ZONE_LIVE THEN EXISTS_TAC `(d:int64,n:num)` THEN
    ASM_REWRITE_TAC[S2N_RKT_CONTAINED_REFL]]);;


let S2N_RKT_ZC_FPL_CH = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (ms:(byte list)list) (s:armstate).
     s2n_rkt_blk_ok conn L
       (read (memory :> bytes64 (word_add conn (word 2752))) s)
       (val(read (memory :> bytes32 (word_add conn (word 2760))) s)) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkt_known pc ka kl io iol))
         (live h) /\
     s2n_int_ch conn live h ms s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_ch conn ms s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[s2n_fpl_ch; S2N_RKT_ZC_APPEND; S2N_RKT_ZC_CONS; S2N_RKT_ZC_NIL;
              LET_DEF; LET_END_DEF] THEN CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_CONN THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  COND_CASES_TAC THENL [REWRITE_TAC[S2N_RKT_ZC_NIL]; ALL_TAC] THEN
  REWRITE_TAC[S2N_RKT_ZC_CONS; S2N_RKT_ZC_NIL; SND] THEN
  FIRST_ASSUM(fun fact -> if is_neg(concl fact) then
    FIRST_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_int_ch"
          with Failure _ -> false)
      then MAP_EVERY ASSUME_TAC
        (CONJUNCTS (REWRITE_RULE [s2n_int_ch; LET_DEF; LET_END_DEF; fact]
          th))
      else NO_TAC) else NO_TAC) THEN
  SUBGOAL_THEN `LENGTH (LAST (FILTER (\m. ~(m = []) /\ HD m =
    tls_msg_client_hello) (ms:(byte list)list))) - 4 < 2 EXP 32` ASSUME_TAC
    THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word 2760)`; `s:armstate`]
                 S2N_RD32_LT) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_rkt_blk_ok conn (L:(int64#num)list) (read (memory :>
    bytes64 (word_add (conn:int64) (word 2752))) (s:armstate)) (LENGTH (LAST
    (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) (ms:(byte
    list)list))) - 4)` ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_rkt_blk_ok conn (L:(int64#num)list) (read (memory :>
     bytes64 (word_add (conn:int64) (word 2752))) (s:armstate)) (val(read
     (memory :> bytes32 (word_add conn (word 2760))) s))` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`;
                `live:H->(int64#num)list`; `h:H`;
                `read (memory :> bytes64 (word_add (conn:int64) (word 2752)))
                  (s:armstate)`;
                `LENGTH (LAST (FILTER (\m. ~(m = []) /\ HD m =
                  tls_msg_client_hello) (ms:(byte list)list))) - 4`]
               S2N_RKT_BLK_REGION) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The regions that the alert call writes are apart from the zone: the nine  *)
(* fields of the connection, the inline buffer of header_in (the data        *)
(* pointer is that of the shape of the stuffers, the high water mark is at   *)
(* most its size 5), the part of the block of buffer_in that `in` views,     *)
(* the stack window and the thread-local block.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_RKT_ZF_T21 = prove
 (`!pc ka kl io iol (conn:int64)
    (live:H->(int64#num)list) (h:H) (regions:(int64#num)list) (hd:int64)
    (hs:num) (sp:int64) (sk:num) (tlsb:int64) (s:armstate).
     PAIRWISE nonoverlapping (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     (hs = 0 \/ MEM (hd,hs) (live h) /\ ~(hd = conn) /\ hs < 2 EXP 64) /\
     ALL (\x. nonoverlapping x (conn,s2n_connection_size))
         (s2n_rkt_known pc ka kl io iol) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkt_known pc ka kl io iol))
         (live h) /\
     ALL (\b. EX (contained b) regions) (live h) /\
     (ALL (nonoverlapping (word_sub sp (word(sk + 130832)),sk + 130832))
          regions /\
      ALL (nonoverlapping (word_sub sp (word(sk + 130832)),sk + 130832))
          (s2n_rkt_known pc ka kl io iol)) /\
     (ALL (nonoverlapping (tlsb,libs2n_tls_size)) regions /\
      ALL (nonoverlapping (tlsb,libs2n_tls_size))
          (s2n_rkt_known pc ka kl io iol)) /\
     read (memory :> bytes64 (word_add conn (word 1632))) s =
       word_add conn (word 1624) /\
     val(read (memory :> bytes32 (word_add conn (word 1664))) s) <= 5 /\
     (read (memory :> bytes64 (word_add conn (word 1712))) s = word 0 /\
      val(read (memory :> bytes32 (word_add conn (word 1744))) s) = 0 \/
      read (memory :> bytes64 (word_add conn (word 1712))) s =
        word_add hd (word 5) /\
      val(read (memory :> bytes32 (word_add conn (word 1744))) s) + 5 <= hs)
     ==> s2n_rkt_zf pc ka kl io iol conn
           (FILTER (\b. ~(b = (hd,hs))) (live h))
           (s2n_rio_ah_w conn sp sk tlsb s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[s2n_rkt_zf; s2n_rio_ah_w; ALL] THEN
  SUBGOAL_THEN
   `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
        (FILTER (\b. ~(b = (conn:int64,s2n_connection_size)))
                (FILTER (\b. ~(b = (hd:int64,hs:num)))
                        ((live:H->(int64#num)list) h)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x:int64#num.
                     nonoverlapping x (conn:int64,s2n_connection_size)`;
                   `live:H->(int64#num)list`; `h:H`; `(hd:int64,hs:num)`;
                   `conn:int64`] S2N_RKT_ALL_FILTER_SUB) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                    `(conn:int64,s2n_connection_size)`]
                   S2N_ZONE_FILTER_CONN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[CONTAINED_REFL]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP S2N_ALL_NONOV_FLIP) THEN
      REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`;
                `FILTER (\b. ~(b = (hd:int64,hs:num)))
                        ((live:H->(int64#num)list) h)`] S2N_RKT_ZF_HOLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_rkt_holes; ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (hd:int64,hs:num))
        (s2n_rkt_zone pc ka kl io iol conn
           (FILTER (\b. ~(b = (hd:int64,hs:num)))
                   ((live:H->(int64#num)list) h)))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_disj(concl th) && (try aconv (lhand(concl th)) `hs:num = 0`
                                with Failure _ -> false)
      then DISJ_CASES_THEN2
        (fun h0 ->
           REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:int64#num` THEN
           DISCH_TAC THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
           MATCH_MP_TAC S2N_RKT_NONOV_EMPTY THEN ACCEPT_TAC h0)
        (fun h1 ->
           MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
                         `iol:num`; `conn:int64`;
                         `live:H->(int64#num)list`; `h:H`; `hd:int64`;
                         `hs:num`; `hs:num`] S2N_RKT_ZF_B) THEN
           ANTS_TAC THENL
            [MAP_EVERY ASSUME_TAC (CONJUNCTS h1) THEN
             ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
           DISCH_THEN ACCEPT_TAC) th
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. MEM b (FILTER (\b. ~(b = (hd:int64,hs:num)))
                             ((live:H->(int64#num)list) h))
                    ==> MEM b (live h)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RKT_ZF_WIN THEN
    MAP_EVERY EXISTS_TAC [`live:H->(int64#num)list`; `h:H`;
                          `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RKT_ZF_WIN THEN
    MAP_EVERY EXISTS_TAC [`live:H->(int64#num)list`; `h:H`;
                          `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RKT_ALL_SUB THEN
    EXISTS_TAC `(word_add (conn:int64) (word 1624),5)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    SUBGOAL_THEN `hs < 2 EXP 64` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_disj(concl th) && (try aconv (lhand(concl th)) `hs:num = 0`
                                  with Failure _ -> false)
        then DISJ_CASES_THEN2 (fun h0 -> MP_TAC h0 THEN ARITH_TAC)
               (fun h1 -> ACCEPT_TAC(CONJUNCT2(CONJUNCT2 h1))) th
        else NO_TAC); ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_disj(concl th) &&
         can (find_term (fun t -> t = `1744`)) (concl th)
      then DISJ_CASES_THEN2 MP_TAC MP_TAC th
      else NO_TAC) THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
      X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
      MATCH_MP_TAC S2N_RKT_NONOV_EMPTY THEN REFL_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_RKT_ALL_SUB THEN
      EXISTS_TAC `(hd:int64,hs:num)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Agreement on a region of the zone, the owned blocks and the heap part.    *)
(* ------------------------------------------------------------------------- *)

let S2N_RKT_AGREE_ZONE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (W:(int64#num)list)
    (s:armstate) (s':armstate) (a:int64) (n:num).
     s2n_rkt_zf pc ka kl io iol conn L W /\
     s2n_negw_agree W s s' /\
     (n = 0 \/ EX (contained (a,n)) (s2n_rkt_zone pc ka kl io iol conn L))
     ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `W:(int64#num)list`;
                `[(a:int64),(n:num)]`; `s:armstate`; `s':armstate`]
               S2N_RKT_ZC_AGREE) THEN
  SUBGOAL_THEN `s2n_rkt_zc pc ka kl io iol conn L [(a:int64),(n:num)]`
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_rkt_zc; ALL; SND] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_agree; ALL]);;

let rkt_zagr (a:term) (n:term) : tactic =
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `W:(int64#num)list`;
                `s:armstate`; `s':armstate`; a; n] S2N_RKT_AGREE_ZONE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN MATCH_MP_TAC S2N_RKT_ZONE_CONN THEN
      CONV_TAC NUM_REDUCE_CONV];
    DISCH_THEN ACCEPT_TAC];;

let s2n_rkt_zfield (off:int) (bits:int) : tactic =
  let ty = (match bits with 8 -> "bytes8" | 16 -> "bytes16"
                          | 32 -> "bytes32" | _ -> "bytes64") in
  let mk st = parse_term ("read (memory :> " ^ ty ^ " (word_add (conn:int64) \
                           (word " ^ string_of_int off ^ "))) (" ^ st ^
                          ":armstate)") in
  let rd = (match bits with 8 -> S2N_RD8 | 16 -> S2N_RD16
                          | 32 -> S2N_RD32 | _ -> S2N_RD64) in
  SUBGOAL_THEN (mk_eq(mk "s'",mk "s")) ASSUME_TAC THENL
   [REWRITE_TAC[rd] THEN AP_TERM_TAC THEN
    rkt_zagr (parse_term ("word_add (conn:int64) (word " ^
                              string_of_int off ^ ")"))
                 (mk_small_numeral (bits / 8));
    ALL_TAC];;

let s2n_rkt_own_bit_fields =
  [1608,64; 1912,64; 168,64; 176,64; 1632,64; 1640,32; 1672,64; 1680,32;
   1752,64; 1760,32; 1788,8; 1816,64; 1824,32; 1872,64; 1880,32; 2752,64;
   2760,32];;

let s2n_rkt_bitiff (off:int) : term =
  parse_term ("(bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word " ^
    string_of_int off ^ "))) (s':armstate)) <=> bit 0 (read (memory :> bytes8 \
    (word_add conn (word " ^ string_of_int off ^ "))) (s:armstate)))");;

let s2n_rkt_owned_stmt = list_mk_forall
 ([`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`; `conn:int64`;
   `L:(int64#num)list`; `W:(int64#num)list`; `s:armstate`; `s':armstate`],
  mk_imp(list_mk_conj
   [`s2n_rkt_zf pc ka kl io iol (conn:int64) (L:(int64#num)list)
       (W:(int64#num)list)`;
    `s2n_negw_agree (W:(int64#num)list) (s:armstate) (s':armstate)`;
    `~bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1748)))
              (s:armstate))`;
    s2n_rkt_bitiff 1668; s2n_rkt_bitiff 1708; s2n_rkt_bitiff 1748;
    s2n_rkt_bitiff 1852],
   `s2n_owned (conn:int64) (s':armstate) = s2n_owned conn (s:armstate)`));;

let S2N_RKT_ZC_FPL_ROOTS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkt_pkgc conn L s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_fpl_roots conn s)`,
  REPEAT GEN_TAC THEN S2N_RKT_HEAP_TAC [s2n_fpl_roots]);;



let S2N_RKT_ZC_FPL_HK34 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv ka2 kl2
    (s:armstate).
     s2n_rkt_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_cfg_rel pkv ka2 kl2 conn cfg s
     ==> s2n_rkt_zc pc ka kl io iol conn L (s2n_rkx_fpl_hk34 cfg conn s)`,

  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC S2N_RKT_ZC_SUBLIST THEN
  EXISTS_TAC `APPEND (s2n_fpl_map (conn:int64) (s:armstate)) (s2n_fp_cfg_rel
    cfg conn s)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[S2N_RKT_ZC_APPEND] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                    `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
                    `ms:(byte list)list`; `s:armstate`] S2N_RKT_ZC_FPL_MAP)
                      THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        if rkx_has_head "s2n_rkt_pkg" th
        then ACCEPT_TAC(find (fun c -> concl c = `s2n_rkt_zc pc ka kl io iol
          conn (L:(int64#num)list) (s2n_fp_cfg_rel cfg (conn:int64)
          (s:armstate))`)
                             (S2N_RKT_PKG_FACTS th))
        else NO_TAC)];
    ALL_TAC] THEN

  (* facts: default slots, certs and pkeys are in the read set of cfg_rel *)
  SUBGOAL_THEN `ALL (\r. MEM r (s2n_fp_cfg_rel cfg (conn:int64) (s:armstate)))
      (s2n_fp_default_certs (read (memory :> bytes64 (word_add conn (word
        s2n_connection__config))) s))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_cfg_rel; LET_DEF; LET_END_DEF; GSYM ALL_MEM; MEM_APPEND]
     THEN
    MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\r. MEM r (s2n_fp_cfg_rel cfg (conn:int64) (s:armstate)))
      (s2n_fp_certs (s2n_default_certs (read (memory :> bytes64 (word_add conn
        (word s2n_connection__config))) s) s) (tls_cfg_certs cfg) s)`
        ASSUME_TAC THENL
   [REWRITE_TAC[S2N_FP_CERTS_IN_CFG_REL]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (s2n_default_certs (read (memory :> bytes64 (word_add
    (conn:int64) (word s2n_connection__config))) (s:armstate)) s) = LENGTH
    (tls_cfg_certs cfg)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if rkx_has_head "s2n_cfg_rel" th
      then MP_TAC(find (fun c -> rkx_has_head "s2n_certs_rel" c)
                   (CONJUNCTS (REWRITE_RULE[s2n_cfg_rel; LET_DEF; LET_END_DEF]
                     th)))
      else NO_TAC) THEN
    MATCH_ACCEPT_TAC S2N_RKX_CERTS_REL_LEN; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\r. MEM r (s2n_fp_cfg_rel cfg (conn:int64) (s:armstate)))
      (s2n_fp_default_pkeys (read (memory :> bytes64 (word_add conn (word
        s2n_connection__config))) s) s)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MP_TAC(SPECL [`s2n_default_certs (read (memory :> bytes64 (word_add
      (conn:int64) (word s2n_connection__config))) (s:armstate)) s`;
                  `tls_cfg_certs cfg`; `s:armstate`] S2N_RKX_PKEYS_IN_CERTS)
                    THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> rkx_has_head "ALL" th && can (find_term (fun t -> t =
        `s2n_fp_certs`)) (concl th))) THEN
    MESON_TAC[]; ALL_TAC] THEN

  REWRITE_TAC[s2n_rkx_fpl_hk34; LET_DEF; LET_END_DEF; ALL_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; MEM_APPEND] THEN MESON_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if rkx_has_head "ALL" th
    then (MP_TAC th THEN
          MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
          X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
          BETA_TAC THEN REWRITE_TAC[MEM_APPEND] THEN ASM_REWRITE_TAC[] THEN
          NO_TAC)
    else NO_TAC));;


let s2n_rkt_heapk_stmt = list_mk_forall
 ([`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`; `conn:int64`;
   `L:(int64#num)list`; `live:H->(int64#num)list`; `h:H`; `cfg:tls_cfg`;
   `ms:(byte list)list`; `pkv:num->int64->num option`; `ka2:int64`;
   `kl2:num`; `W:(int64#num)list`; `s:armstate`; `s':armstate`],
  mk_imp(list_mk_conj
   [`s2n_rkt_zf pc ka kl io iol (conn:int64) (L:(int64#num)list)
       (W:(int64#num)list)`;
    `s2n_negw_agree (W:(int64#num)list) (s:armstate) (s':armstate)`;
    `s2n_rkt_pkg pc ka kl io iol (cfg:tls_cfg) (ms:(byte list)list)
       (conn:int64) (L:(int64#num)list) (s:armstate)`;
    `s2n_rkt_pkgc (conn:int64) (L:(int64#num)list) (s:armstate)`;
    `s2n_cfg_rel (pkv:num->int64->num option) (ka2:int64) (kl2:num)
       (conn:int64) (cfg:tls_cfg) (s:armstate)`;
    `~bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1748)))
              (s:armstate))`;
    s2n_rkt_bitiff 1668; s2n_rkt_bitiff 1708; s2n_rkt_bitiff 1748;
    s2n_rkt_bitiff 1852;
    `s2n_mp_heap_k pc (cfg:tls_cfg) (conn:int64)
       (live:H->(int64#num)list) (h:H) (ms:(byte list)list) (s:armstate)`],
   `s2n_mp_heap_k pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list)
      (h:H) (ms:(byte list)list) (s':armstate)`));;

let S2N_RKT_OWNED_EQ = prove(s2n_rkt_owned_stmt,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MAP_EVERY (fun (off,bits) -> s2n_rkt_zfield off bits) s2n_rkt_own_bit_fields
  THEN CONV_TAC(BINOP_CONV s2n_rkx_own_conv) THEN ASM_REWRITE_TAC[]);;

let S2N_RKT_HEAPK_XF = prove(s2n_rkt_heapk_stmt,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS o
    check (fun th -> rkt_head_is "s2n_rkt_pkg" (concl th))) THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKT_PKG_FACTS o
    check (fun th -> rkt_head_is "s2n_rkt_pkgc" (concl th))) THEN
  SUBGOAL_THEN `s2n_rkt_zc pc ka kl io iol (conn:int64)
    (L:(int64#num)list) (s2n_fpl_roots conn (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
                  `ms:(byte list)list`; `s:armstate`]
                 S2N_RKT_ZC_FPL_ROOTS) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_rkt_zc pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (s2n_fp_foreign cfg conn ms (s:armstate))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_foreign; S2N_RKT_ZC_APPEND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fpl_roots (conn:int64) (s:armstate)) s
    (s':armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RKT_ZC_AGREE THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
                          `iol:num`; `conn:int64`; `L:(int64#num)list`;
                          `W:(int64#num)list`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_foreign cfg (conn:int64) ms (s:armstate)) s
    (s':armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RKT_ZC_AGREE THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
                          `iol:num`; `conn:int64`; `L:(int64#num)list`;
                          `W:(int64#num)list`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_fp_foreign cfg (conn:int64) ms (s':armstate) =
                s2n_fp_foreign cfg conn ms (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:armstate`; `s':armstate`; `cfg:tls_cfg`; `conn:int64`;
                  `ms:(byte list)list`] S2N_FP_FOREIGN_EQ) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add (conn:int64) (word 8)))
                  (s':armstate) =
                read (memory :> bytes64 (word_add conn (word 8)))
                  (s:armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN
    rkt_zagr `word_add (conn:int64) (word 8)` `8`; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if rkt_head_is "s2n_mp_heap_k" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[S2N_RKX_HEAPK_SPLIT] th))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]) THEN
  SUBGOAL_THEN `s2n_rkx_hk34 cfg (conn:int64) (live:H->(int64#num)list)
                  (h:H) (s':armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `live:H->(int64#num)list`;
                  `h:H`; `s:armstate`; `s':armstate`] S2N_RKX_HK34_AGREE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC S2N_RKT_ZC_AGREE THEN
      MAP_EVERY EXISTS_TAC [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
                            `iol:num`; `conn:int64`; `L:(int64#num)list`;
                            `W:(int64#num)list`] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                    `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
                    `ms:(byte list)list`; `pkv:num->int64->num option`;
                    `ka2:int64`; `kl2:num`; `s:armstate`]
                   S2N_RKT_ZC_FPL_HK34) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> ACCEPT_TAC(EQ_MP (SYM th)
        (ASSUME `s2n_rkx_hk34 cfg (conn:int64) (live:H->(int64#num)list)
                   (h:H) (s:armstate)`)))];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_owned (conn:int64) (s':armstate) =
                s2n_owned conn (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`; `W:(int64#num)list`;
                  `s:armstate`; `s':armstate`] S2N_RKT_OWNED_EQ) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[S2N_RKX_HEAPK_SPLIT; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let () =
  s2n_rkt_xf_table := map (fun (n,a,z) -> (n, s2n_rkt_xf_build a z))
   ["s2n_srv_env", S2N_AGREE_ENV, S2N_RKT_ZC_FPL_ENV;
    "s2n_srv_fields_in", S2N_AGREE_FIELDS_IN, S2N_RKT_ZC_FPL_FIELDS;
    "s2n_srv_cb", S2N_AGREE_CB, S2N_RKT_ZC_FPL_CB;
    "s2n_cfg_rel", S2N_AGREE_CFG_REL, S2N_RKT_ZC_FPL_CFG_REL;
    "s2n_cfg_ok", S2N_AGREE_CFG_OK, S2N_RKT_ZC_FPL_CFG_OK;
    "s2n_srv_out", S2N_AGREE_OUT, S2N_RKT_ZC_FPL_OUT;
    "s2n_rel_rec", S2N_AGREE_REL_REC, S2N_RKT_ZC_FPL_REL_REC;
    "s2n_int_sid", S2N_AGREE_SID, S2N_RKT_ZC_FPL_SID;
    "s2n_int_hashes", S2N_AGREE_HASHES, S2N_RKT_ZC_FPL_HASHES;
    "s2n_drv_secrets", S2N_AGREE_DRV_SECRETS, S2N_RKT_ZC_FPL_SECRETS;
    "s2n_int_choice", S2N_AGREE_CHOICE, S2N_RKT_ZC_FPL_CHOICE;
    "s2n_int_aead", S2N_AGREE_AEAD, S2N_RKT_ZC_FPL_AEAD;
    "s2n_int_kex", S2N_AGREE_KEX, S2N_RKT_ZC_FPL_KEX;
    "s2n_int_hio", S2N_AGREE_HIO, S2N_RKT_ZC_FPL_HIO;
    "s2n_int_suite", S2N_AGREE_SUITE, S2N_RKT_ZC_FPL_SUITE;
    "s2n_int_scheme", S2N_AGREE_SCHEME, S2N_RKT_ZC_FPL_SCHEME;
    "s2n_int_out", S2N_AGREE_INT_OUT, S2N_RKT_ZC_FPL_INT_OUT;
    "s2n_int_map", S2N_AGREE_MAP, S2N_RKT_ZC_FPL_MAP;
    "s2n_srv_heap", S2N_AGREE_HEAP, S2N_RKT_ZC_FPL_HEAP;
    "s2n_int_misc", S2N_AGREE_MISC, S2N_RKT_ZC_FPL_MISC;
    "s2n_int_fresh", S2N_AGREE_FRESH, S2N_RKT_ZC_FPL_FRESH;
    "s2n_int_ch", S2N_AGREE_CH, S2N_RKT_ZC_FPL_CH];;
let S2N_RKT_XF_TIE = s2n_rkt_xf_build S2N_AGREE_TIE S2N_RKT_ZC_FPL_IO;;
