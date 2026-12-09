(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE SECOND ZONE: THE INVARIANT IS BLIND TO WHAT A HANDLER WRITES IN       *)
(* HANDSHAKE.IO.                                                             *)
(*                                                                           *)
(* The handlers of the change_cipher_spec record and of the header of a      *)
(* message write the stuffer handshake.io of the connection: the first bytes *)
(* of its blob, and its write cursor and high water mark (the 8 bytes of the *)
(* connection at the offset 1900), besides the stack and the thread-local    *)
(* block. The blindness lemmas of the write pass                             *)
(* (s2n_imw_env_blind_proof.ml) have windows that are apart from the zone    *)
(* of s2n_inv_zone.ml (the connection but the flag and the event, the known  *)
(* regions, the live blocks other than the connection): the two regions here *)
(* are INSIDE it, so that its classification (every region that a part of    *)
(* the invariant reads is empty or in the zone) does not say that no part    *)
(* reads them.                                                               *)
(*                                                                           *)
(* s2n_ikc_zone is the zone without the bytes 1900 to 1907 of the connection *)
(* and over a list L of live blocks that is to be the live blocks but the    *)
(* blob of handshake.io. The classification lemmas of the parts of           *)
(* s2n_hsl_rest (the invariant without the stuffer handshake.io and its own  *)
(* part) are proved again for it, from a package of facts about the blocks   *)
(* that the connection owns and the regions that it reads through pointers   *)
(* (s2n_ikc_pkg). The package follows from the heap part of the invariant    *)
(* (s2n_int_heap: the twelve owned blocks are live and pairwise apart, and   *)
(* the foreign regions are apart from all of them) when handshake.io owns a  *)
(* block of its own (s2n_int_hio): S2N_IKC_PKG_OF. With the agreement lemmas *)
(* of s2n_inv_foot*.ml they give the transfer lemmas of the parts            *)
(* (s2n_ikc_xf_build), as in s2n_inv_xfer.ml. The window of the handlers is  *)
(* apart from this zone (S2N_IKC_ZF_CORE, from the facts of the environment  *)
(* and the allocator model); the lemma S2N_IKC_BLIND is in                   *)
(* s2n_imw_kblind_ccs_proof.ml.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_xfer.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;

(* ========================================================================= *)
(* The zone and its base lemmas                                              *)
(* ========================================================================= *)

let s2n_ikc_cpieces = new_definition
 `s2n_ikc_cpieces (conn:int64) : (int64#num)list =
    [conn,1900; word_add conn (word 1908),2372]`;;

let s2n_ikc_zone = new_definition
 `s2n_ikc_zone (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num)
    (conn:int64) (L:(int64#num)list) : (int64#num)list =
    APPEND (s2n_ikc_cpieces conn)
     (APPEND (s2n_negw_known pc ka kl io iol)
             (FILTER (\b. ~(b = (conn,s2n_connection_size))) L))`;;

let s2n_ikc_zc = new_definition
 `s2n_ikc_zc (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num)
    (conn:int64) (L:(int64#num)list) (R:(int64#num)list) <=>
    ALL (\r. SND r = 0 \/
             EX (contained r) (s2n_ikc_zone pc ka kl io iol conn L)) R`;;

let s2n_ikc_zf = new_definition
 `s2n_ikc_zf (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num)
    (conn:int64) (L:(int64#num)list) (W:(int64#num)list) <=>
    ALL (\w. ALL (nonoverlapping w)
               (s2n_ikc_zone pc ka kl io iol conn L)) W`;;

let S2N_IKC_ZC_NIL = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L []`,
  REWRITE_TAC[s2n_ikc_zc; ALL]);;

let S2N_IKC_ZC_CONS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) r R.
     s2n_ikc_zc pc ka kl io iol conn L (CONS r R) <=>
     (SND r = 0 \/ EX (contained r)
                       (s2n_ikc_zone pc ka kl io iol conn L)) /\
     s2n_ikc_zc pc ka kl io iol conn L R`,
  REWRITE_TAC[s2n_ikc_zc; ALL]);;

let S2N_IKC_ZC_APPEND = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) A B.
     s2n_ikc_zc pc ka kl io iol conn L (APPEND A B) <=>
     s2n_ikc_zc pc ka kl io iol conn L A /\
     s2n_ikc_zc pc ka kl io iol conn L B`,
  REWRITE_TAC[s2n_ikc_zc; ALL_APPEND]);;

let S2N_IKC_ZC_AGREE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (W:(int64#num)list) (R:(int64#num)list) (s:armstate) (s':armstate).
     s2n_ikc_zf pc ka kl io iol conn L W /\
     s2n_ikc_zc pc ka kl io iol conn L R /\
     s2n_negw_agree W s s'
     ==> s2n_agree R s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikc_zf; s2n_ikc_zc; s2n_negw_agree] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_AGREE_OUTSIDE THEN
  EXISTS_TAC `W:(int64#num)list` THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_ZONE_ALL THEN
    EXISTS_TAC `s2n_ikc_zone (pc:num) (ka:int64) (kl:num) (io:int64)
                  (iol:num) (conn:int64) (L:(int64#num)list)` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_IKC_ZC_SUB = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (r:int64#num) (b:int64#num).
     contained r b /\
     (SND b = 0 \/ EX (contained b)
                      (s2n_ikc_zone pc ka kl io iol conn L))
     ==> SND r = 0 \/ EX (contained r)
                         (s2n_ikc_zone pc ka kl io iol conn L)`,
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

let S2N_IKC_ZONE_LIVE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (b:int64#num) (r:int64#num).
     MEM b L /\ ~(b = (conn,s2n_connection_size)) /\ contained r b
     ==> EX (contained r) (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_ikc_zone; S2N_EX_APPEND] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[MEM_FILTER]);;

let S2N_IKC_ZONE_KNOWN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (b:int64#num) (r:int64#num).
     MEM b (s2n_negw_known pc ka kl io iol) /\ contained r b
     ==> EX (contained r) (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_ikc_zone; S2N_EX_APPEND] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]);;

let S2N_IKC_ZONE_CONN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) k n.
     (k + n <= 1900 \/ 1908 <= k /\ k + n <= 4280)
     ==> EX (contained (word_add conn (word k),n))
            (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[s2n_ikc_zone; S2N_EX_APPEND; s2n_ikc_cpieces; EX] THEN
  DISJ1_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    DISJ2_TAC THEN
    SUBGOAL_THEN `word_add conn (word k):int64 =
                  word_add (word_add conn (word 1908)) (word(k - 1908))`
     SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]]]);;

let S2N_IKC_ZONE_PTR_FIELD = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (p:int64) sz k n.
     k + n <= 4096 /\ k + n <= sz /\ sz < 2 EXP 64 /\ ~(sz =
       s2n_connection_size) /\
     (p = word 0 \/ MEM (p,sz) L)
     ==> EX (contained (word_add p (word k),n))
            (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC S2N_IKC_ZONE_KNOWN THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_negw_known; MEM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC S2N_IKC_ZONE_LIVE THEN EXISTS_TAC `(p:int64,sz:num)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The read sets that are fields of the connection                           *)
(* ========================================================================= *)

let S2N_IKC_FIELDS_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS; S2N_IKC_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_CONN THEN
  CONV_TAC NUM_REDUCE_CONV;;

let S2N_IKC_ZC_FPL_FIELDS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_fields conn)`,
  REPEAT GEN_TAC THEN S2N_IKC_FIELDS_TAC [s2n_fpl_fields]);;

let S2N_IKC_ZC_FPL_CB = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_cb conn)`,
  REPEAT GEN_TAC THEN S2N_IKC_FIELDS_TAC [s2n_fpl_cb]);;

let S2N_IKC_ZC_FPL_HEAP = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_heap conn)`,
  REPEAT GEN_TAC THEN S2N_IKC_FIELDS_TAC [s2n_fpl_heap]);;

let S2N_IKC_ZC_FPL_MISC = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_misc conn)`,
  REPEAT GEN_TAC THEN S2N_IKC_FIELDS_TAC [s2n_fpl_misc]);;

(* the five stuffers of s2n_hsl_int_bufs_nohio: none is handshake.io *)
let S2N_IKC_ZC_FPL_BUFS5 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_bufs conn)`,
  REPEAT GEN_TAC THEN
  S2N_IKC_FIELDS_TAC [s2n_fpl_bufs; s2n_fp_stuffer]);;

let S2N_IKC_ZC_FPL_SCHEME = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_scheme conn)`,
  REPEAT GEN_TAC THEN S2N_IKC_FIELDS_TAC [s2n_fpl_scheme]);;

let S2N_IKC_ZC_FPL_POS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_pos conn)`,
  REPEAT GEN_TAC THEN S2N_IKC_FIELDS_TAC [s2n_fpl_pos]);;

(* the known regions *)
let S2N_IKC_KNOWN_ATOM_TAC : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_KNOWN THEN
  FIRST (map (fun b ->
    (EXISTS_TAC b THEN CONJ_TAC THENL
      [REWRITE_TAC[s2n_negw_known; MEM];
       FIRST [REWRITE_TAC[CONTAINED_REFL] THEN NO_TAC;
              MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN
              CONV_TAC NUM_REDUCE_CONV]]) THEN NO_TAC)
    [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
     `(word(pc + 1016080):int64,205832)`; `(ka:int64,kl:num)`;
     `(io:int64,iol:num)`]);;

let S2N_IKC_ZC_FPL_ENV = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_env pc)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fpl_env; S2N_IKC_ZC_CONS; S2N_IKC_ZC_NIL] THEN
  S2N_IKC_KNOWN_ATOM_TAC);;

let S2N_IKC_ZC_FPL_IO = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_io io iol)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fpl_io; S2N_IKC_ZC_CONS; S2N_IKC_ZC_NIL] THEN
  S2N_IKC_KNOWN_ATOM_TAC);;

let S2N_IKC_ZC_KA = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list).
     s2n_ikc_zc pc ka kl io iol conn L [ka,kl]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_IKC_ZC_CONS; S2N_IKC_ZC_NIL] THEN
  S2N_IKC_KNOWN_ATOM_TAC);;

(* ========================================================================= *)
(* Blocks that are not the connection or handshake.io                        *)
(* ========================================================================= *)

let s2n_ikc_blk_ok = new_definition
 `s2n_ikc_blk_ok (conn:int64) (L:(int64#num)list) (d:int64) (size:num) <=>
    d = word 0 \/ size = 0 \/
    MEM (d,size) L /\ ~((d,size) = (conn,s2n_connection_size))`;;

(* a non-empty region is not equal to a region that is apart from it *)
let S2N_IKC_NONOV_NE = prove
 (`!(x:int64#num) (y:int64#num).
     nonoverlapping x y /\ ~(SND x = 0) ==> ~(x = y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SND; PAIR_EQ] THEN STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  ASM_MESON_TAC[S2N_CONTAINED_NONEMPTY_OVERLAP; CONTAINED_REFL; SND]);;

(* a non-empty region inside a region that it is apart from is impossible *)
let S2N_IKC_CONTAINED_NONOV = prove
 (`!(r:int64#num) (b:int64#num).
     contained r b /\ nonoverlapping r b ==> SND r = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int64#num`; `b:int64#num`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ASM_CASES_TAC `SND(r:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* the facts about the twelve owned regions that are used: the connection *)
(* and handshake.io (the tenth) are apart from the others                  *)
let S2N_IKC_PW12 = prove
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
         nonoverlapping x1 x10 /\ nonoverlapping x2 x10 /\
         nonoverlapping x3 x10 /\ nonoverlapping x4 x10 /\
         nonoverlapping x5 x10 /\ nonoverlapping x6 x10 /\
         nonoverlapping x7 x10 /\ nonoverlapping x8 x10 /\
         nonoverlapping x9 x10 /\ nonoverlapping x10 x11 /\
         nonoverlapping x11 x10`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]);;

(* NULL, empty, or a live block that is neither the connection nor hdata *)
let S2N_IKC_BLK_OK_OF = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (bh:int64#num)
    (d:int64) size.
     (SND (s2n_fp_blk d size) = 0 \/ MEM (s2n_fp_blk d size) (live h)) /\
     nonoverlapping (conn,s2n_connection_size) (s2n_fp_blk d size) /\
     nonoverlapping (s2n_fp_blk d size) bh
     ==> s2n_ikc_blk_ok conn (FILTER (\b. ~(b = bh)) (live h)) d size`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikc_blk_ok; s2n_fp_blk; SND] THEN
  ASM_CASES_TAC `d:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `size = 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[MEM_FILTER] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`(d:int64,size:num)`; `bh:int64#num`]
                 S2N_IKC_NONOV_NE) THEN ASM_REWRITE_TAC[SND];
    MP_TAC(SPECL [`(d:int64,size:num)`; `(conn:int64,s2n_connection_size)`]
                 S2N_IKC_NONOV_NE) THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[SND]]);;

(* ========================================================================= *)
(* The foreign regions in the zone                                           *)
(* ========================================================================= *)

let ikc_has_const name tm =
  can (find_term (fun t -> try fst(dest_const t) = name
                           with Failure _ -> false)) tm;;

let ikc_head_is name tm =
  (try fst(dest_const(fst(strip_comb tm))) = name with Failure _ -> false);;

let ikc_is_all tm = ikc_head_is "ALL" tm;;

let ikc_is_all_foreign th =
  ikc_is_all (concl th) && ikc_has_const "s2n_fp_foreign" (concl th);;

(* the conjuncts of s2n_int_heap, as assumptions *)
let S2N_IKC_HEAP_FACTS_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    if ikc_head_is "s2n_int_heap" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th))
    else NO_TAC);;

let S2N_IKC_ZC_FOREIGN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (hd:int64) (hs:num) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word 1872))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1880))) s) = hs /\
     ~(hd = word 0) /\ ~(hs = 0)
     ==> s2n_ikc_zc pc ka kl io iol conn (FILTER (\b. ~(b = (hd,hs))) (live h))
           (s2n_fp_foreign cfg conn ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_ikc_zc] THEN
  S2N_IKC_HEAP_FACTS_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if ikc_is_all_foreign th then MP_TAC th else NO_TAC) THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN
  STRIP_TAC THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EX]) THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_IKC_ZONE_KNOWN THEN
    FIRST (map (fun b -> (EXISTS_TAC b THEN
        CONJ_TAC THENL [REWRITE_TAC[s2n_negw_known; MEM]; ASM_REWRITE_TAC[]])
        THEN NO_TAC)
      [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
       `(word(pc + 1016080):int64,205832)`]);
    ASM_CASES_TAC `SND (r:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM] o
      check (fun th -> match concl th with
          Comb(Comb(Const("EX",_),_),_) -> true | _ -> false)) THEN
    FIRST_X_ASSUM(fun th ->
      if ikc_is_all (concl th) && ikc_has_const "s2n_owned" (concl th) &&
         ikc_has_const "nonoverlapping" (concl th) &&
         not (ikc_has_const "SND" (concl th))
      then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
                              th)
      else NO_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    SUBGOAL_THEN `nonoverlapping (r:int64#num) (hd:int64,hs:num)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if ikc_has_const "s2n_fp_blk" (concl th) &&
           ikc_head_is "nonoverlapping" (concl th) &&
           can (find_term (fun t -> t = `1872`)) (concl th)
        then MP_TAC(REWRITE_RULE[s2n_fp_blk;
          ASSUME `read (memory :> bytes64 (word_add conn (word 1872)))
                    (s:armstate) = hd`;
          ASSUME `val(read (memory :> bytes32 (word_add conn (word 1880)))
                        (s:armstate)) = hs`;
          ASSUME `~(hd:int64 = word 0)`] th) THEN REWRITE_TAC[]
        else NO_TAC);
      ALL_TAC] THEN
    MATCH_MP_TAC S2N_IKC_ZONE_LIVE THEN EXISTS_TAC `b:int64#num` THEN
    ASM_REWRITE_TAC[MEM_FILTER] THEN
    CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[S2N_IKC_CONTAINED_NONOV]]);;

(* ========================================================================= *)
(* The package of facts about the blocks                                     *)
(* ========================================================================= *)

let s2n_ikc_pkg = new_definition
 `s2n_ikc_pkg (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num)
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
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__initial))) s = word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__initial))) s,
          s2n_crypto_parameters_size) L) /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) s = word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__secure))) s,
          s2n_crypto_parameters_size) L) /\
    ALL (\off. bit 0 (read (memory :> bytes8
                    (word_add conn (word (off + 36)))) s)
                    ==> s2n_ikc_blk_ok conn L
                         (read (memory :> bytes64
                           (word_add conn (word off))) s)
                         (val(read (memory :> bytes32
                           (word_add conn (word (off + 8)))) s)))
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out;
         s2n_connection__alert_in] /\
    s2n_ikc_blk_ok conn L
      (read (memory :> bytes64 (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s)
      (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__client_hello__raw_message__size))) s)) /\
    s2n_ikc_zc pc ka kl io iol conn L (s2n_fp_config conn s) /\
    s2n_ikc_zc pc ka kl io iol conn L (s2n_fp_cfg_rel cfg conn s) /\
    s2n_ikc_zc pc ka kl io iol conn L (s2n_fp_cfg_ok conn s) /\
    s2n_ikc_zc pc ka kl io iol conn L (s2n_pol_regions conn s) /\
    s2n_ikc_zc pc ka kl io iol conn L (s2n_fp_suite conn s) /\
    s2n_ikc_zc pc ka kl io iol conn L (s2n_fp_kex conn s) /\
    s2n_ikc_zc pc ka kl io iol conn L (s2n_fp_choice ms conn s)`;;

(* a live block apart from hdata is in the filtered list *)
let S2N_IKC_MEM_OK = prove
 (`!(live:H->(int64#num)list) (h:H) (bh:int64#num) (c:int64#num).
     MEM c (live h) /\ nonoverlapping bh c /\ ~(SND bh = 0)
     ==> MEM c (FILTER (\b. ~(b = bh)) (live h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MEM_FILTER] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`bh:int64#num`; `c:int64#num`] S2N_IKC_NONOV_NE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_IKC_PTR_OK = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (bh:int64#num)
    (p:int64) sz.
     (SND (s2n_fp_blk p sz) = 0 \/ MEM (s2n_fp_blk p sz) (live h)) /\
     nonoverlapping (conn,s2n_connection_size) (s2n_fp_blk p sz) /\
     nonoverlapping (s2n_fp_blk p sz) bh /\ ~(sz = 0)
     ==> p = word 0 \/ MEM (p,sz) (FILTER (\b. ~(b = bh)) (live h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `bh:int64#num`; `p:int64`; `sz:num`] S2N_IKC_BLK_OK_OF) THEN
  ASM_REWRITE_TAC[s2n_ikc_blk_ok] THEN MESON_TAC[]);;

let S2N_IKC_PKG_TAC : tactic =
  FIRST [MATCH_MP_TAC S2N_IKC_MEM_OK THEN ASM_REWRITE_TAC[SND] THEN NO_TAC;
         MATCH_MP_TAC S2N_IKC_PTR_OK THEN EXISTS_TAC `conn:int64` THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         DISCH_TAC THEN
         POP_ASSUM(fun c -> ASSUME_TAC c THEN
                   RULE_ASSUM_TAC(REWRITE_RULE[c]) THEN ASSUME_TAC c) THEN
         MATCH_MP_TAC S2N_IKC_BLK_OK_OF THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         MATCH_MP_TAC S2N_IKC_BLK_OK_OF THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC];;

let S2N_IKC_PKG_OF = prove
 (`!pc ka kl io iol cfg ms (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word 1872))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1880))) s) = hs /\
     ~(hd = word 0) /\ ~(hs = 0)
     ==> s2n_ikc_pkg pc ka kl io iol cfg ms conn
           (FILTER (\b. ~(b = (hd,hs))) (live h)) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(SPECL [`ka:int64`; `kl:num`; `io:int64`; `iol:num`]
                 (MATCH_MP S2N_IKC_ZC_FOREIGN th)) THEN
    STRIP_ASSUME_TAC th) THEN
  S2N_IKC_HEAP_FACTS_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if ikc_head_is "PAIRWISE" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_IKC_PW12
           (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikc_is_all (concl th) && ikc_has_const "s2n_owned" (concl th) &&
       ikc_has_const "MEM" (concl th) && ikc_has_const "SND" (concl th) &&
       not (ikc_has_const "nonoverlapping" (concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF;
                                           LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikc_is_all (concl th) && ikc_head_is "s2n_owned" (rand(concl th)) &&
       ikc_has_const "nonoverlapping" (concl th) &&
       not (ikc_has_const "MEM" (concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF;
                                           LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  SUBGOAL_THEN
   `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872)))
                  (s:armstate))
               (val (read (memory :> bytes32 (word_add conn (word 1880))) s))
    = (hd:int64,hs:num)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_fp_blk]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872)))
                  (s:armstate))
               (val (read (memory :> bytes32 (word_add conn (word 1880))) s))
    = (hd:int64,hs:num)`]) THEN
  FIRST_X_ASSUM(fun th ->
    if ikc_head_is "s2n_ikc_zc" (concl th) &&
       ikc_has_const "s2n_fp_foreign" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_fp_foreign;
                                          S2N_IKC_ZC_APPEND] th))
    else NO_TAC) THEN
  SUBGOAL_THEN
   `nonoverlapping (hd:int64,hs:num)
      (read (memory :> bytes64 (word_add conn (word 8))) (s:armstate),552)`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_disj(concl th) && (try aconv (lhand(concl th)) `hs:num = 0`
                                with Failure _ -> false)
      then DISJ_CASES_THEN2 (fun h0 -> CONTR_TAC(MP (NOT_ELIM(ASSUME
             `~(hs:num = 0)`)) h0)) ACCEPT_TAC th
      else NO_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[s2n_ikc_pkg; ALL] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN S2N_IKC_PKG_TAC);;

(* ========================================================================= *)
(* The read sets that follow pointers of the connection                      *)
(* ========================================================================= *)

(* the facts of the package, as assumptions (the implications of the     *)
(* stuffers split, the offsets of the flags as numerals)                  *)
let S2N_IKC_PKG_FACTS =
  fun th ->
    CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (REWRITE_RULE[s2n_ikc_pkg; ALL; S2N_WORD_ADD_NEST] th));;

(* a region (word_add P (word K), n) of a block pointed to by P, a pointer *)
(* that is NULL or a block of L (the fact is among the assumptions)        *)
let S2N_IKC_PTR_TAC : tactic =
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
    (DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_PTR_FIELD THEN EXISTS_TAC sz THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV) (asl,w);;

let S2N_IKC_FIELDS_PTR_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS; S2N_IKC_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_CONN THEN
         CONV_TAC NUM_REDUCE_CONV;
         S2N_IKC_PTR_TAC];;

let S2N_IKC_ZC_FPL_REL_REC = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_rel_rec conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS) THEN
  S2N_IKC_FIELDS_PTR_TAC [s2n_fpl_rel_rec]);;

let S2N_IKC_ATOM_TAC : tactic =
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_CONN THEN
         FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ASM_ARITH_TAC];
         S2N_IKC_PTR_TAC;
         S2N_IKC_KNOWN_ATOM_TAC];;

let S2N_IKC_LIST_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS; S2N_IKC_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN S2N_IKC_ATOM_TAC;;

let S2N_IKC_ZC_FPL_AEAD = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0 (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms0 conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_aead ka kl conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS) THEN
  S2N_IKC_LIST_TAC [s2n_fpl_aead; s2n_fpl_aead_c]);;

let S2N_IKC_ZC_FPL_INT_OUT = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_int_out conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS) THEN
  S2N_IKC_LIST_TAC [s2n_fpl_int_out; s2n_fp_stuffer]);;

let S2N_IKC_ZC_FPL_REL_KEYS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_rel_keys ka kl conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS) THEN
  S2N_IKC_LIST_TAC [s2n_fpl_rel_keys]);;

let S2N_IKC_ZC_FPL_SECRETS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) ms.
     s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_secrets conn ms)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `tls_ms_suite ms` S2N_HL_LE) THEN DISCH_TAC THEN
  S2N_IKC_LIST_TAC [s2n_fpl_secrets; s2n_tls13_secret_slot_gcc13_O2]);;

(* configuration ===== *)

let S2N_IKC_ZC_SUBLIST = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) F R.
     s2n_ikc_zc pc ka kl io iol conn L F /\ ALL (\r. MEM r F) R
     ==> s2n_ikc_zc pc ka kl io iol conn L R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikc_zc; GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_IKC_ZC_MEM = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (R:(int64#num)list) (b:int64#num) (r:int64#num).
     s2n_ikc_zc pc ka kl io iol conn L R /\ MEM b R /\ contained r b
     ==> SND r = 0 \/ EX (contained r)
                          (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikc_zc; GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_IKC_ZC_SUB THEN EXISTS_TAC `b:int64#num` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[]]);;

let S2N_IKC_ZC_MEM2 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (R:(int64#num)list) (c:int64) (m:num) (a:int64) (n:num).
     s2n_ikc_zc pc ka kl io iol conn L R /\ MEM (c,m) R /\
     contained (a,n) (c,m)
     ==> n = 0 \/ EX (contained (a,n))
                       (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`;
                `R:(int64#num)list`; `(c:int64,m:num)`; `(a:int64,n:num)`]
               S2N_IKC_ZC_MEM) THEN
  ASM_REWRITE_TAC[SND]);;

let S2N_IKC_HEAP_TAC (defs:thm list) : tactic =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS) THEN
  REWRITE_TAC (defs @ [S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS; S2N_IKC_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKC_ATOM_TAC];;

let S2N_IKC_ZC_FPL_CFG_REL = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_cfg_rel ka kl cfg conn s)`,
  REPEAT GEN_TAC THEN
  S2N_IKC_HEAP_TAC [s2n_fpl_cfg_rel; s2n_fpl_cfg_rel_c]);;

let S2N_IKC_ZC_FPL_MAP = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_map conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS) THEN
  REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKC_ZC_APPEND;
              S2N_IKC_ZC_CONS; S2N_IKC_ZC_NIL] THEN
  CONJ_TAC THENL
   [S2N_IKC_ATOM_TAC;
    MATCH_MP_TAC S2N_IKC_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]]);;

let S2N_IKC_ZC_FPL_SUITE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_suite conn s)`,
  REPEAT GEN_TAC THEN
  S2N_IKC_HEAP_TAC [s2n_fpl_suite; s2n_fpl_roots; s2n_fpl_pol;
                    s2n_fpl_polbase]);;

let S2N_IKC_ZC_FPL_CHOICE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_choice ms conn s)`,
  REPEAT GEN_TAC THEN
  S2N_IKC_HEAP_TAC [s2n_fpl_choice; s2n_fpl_roots; s2n_fp_default_certs;
                    MAP]);;

let S2N_IKC_ZC_FPL_KEX = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_kex ka kl conn s)`,
  REPEAT GEN_TAC THEN S2N_IKC_HEAP_TAC [s2n_fpl_kex]);;

(* ========================================================================= *)
(* Ranges inside the blobs of the stuffers                                   *)
(* ========================================================================= *)

let S2N_IKC_ZC_RANGE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (d:int64) size rc wc.
     rc <= wc /\ wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_ikc_blk_ok conn L d size
     ==> wc - rc = 0 \/
         EX (contained (word_add d (word rc),wc - rc))
            (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikc_blk_ok] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `size = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    DISJ1_TAC THEN ASM_ARITH_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_LIVE THEN
    EXISTS_TAC `(d:int64,size:num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2 EXP 32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]]);;

let S2N_IKC_ZC_RANGE_OFF = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (d:int64) size k rc wc.
     rc <= wc /\ k + wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_ikc_blk_ok conn L d size
     ==> wc - rc = 0 \/
         EX (contained (word_add d (word (k + rc)),wc - rc))
            (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `d:int64`;
                `size:num`; `k + rc`; `k + wc`] S2N_IKC_ZC_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k + wc) - (k + rc) = wc - rc` SUBST1_TAC THENL
   [ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

(* the facts of the shape, the buffers and the package, as assumptions *)
let S2N_IKC_FACTS_TAC : tactic =
  DISCH_THEN(fun th ->
    let (hp,bf,pk) = (match CONJUNCTS th with
      hp::bf::pk::_ -> (hp,bf,pk) | _ -> failwith "S2N_IKC_FACTS_TAC") in
    let shape = find (negw_has_head "s2n_int_shape")
                  (CONJUNCTS (REWRITE_RULE[s2n_int_heap] hp)) in
    let shf = CONJUNCTS (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF;
                                      LET_END_DEF; S2N_WORD_ADD_NEST] shape) in
    let pkf = S2N_IKC_PKG_FACTS pk in
    let bfs = CONJUNCTS (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL;
                           LET_DEF; LET_END_DEF; S2N_WORD_ADD_NEST] bf) in
    let eq5 = find (fun t -> try (rand(concl t) = `word 5:int32`) with _ ->
      false) shf in
    let v5 = CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
               (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
                  (AP_TERM `val:int32->num` eq5)) in
    MAP_EVERY ASSUME_TAC (v5 :: shf @ pkf @ bfs)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

(* a region (word_add D (word RC), WC - RC), D the data pointer of a stuffer *)
let S2N_IKC_RANGE_ATOM_TAC : tactic =
  fun (asl,w) ->
    let ex = rand w in
    let r = rand(rand(rator ex)) in
    let (a,_) = dest_pair r in
    let (d,_) = dest_binop `word_add:int64->int64->int64` a in
    let off = Num.int_of_num(dest_numeral(find_term is_numeral d)) in
    let rd32 ofs = parse_term ("val(read (memory :> bytes32 (word_add conn " ^
                             "(word " ^ string_of_int ofs ^ "))) s)") in
    (MATCH_MP_TAC S2N_IKC_ZC_RANGE THEN EXISTS_TAC (rd32 (off + 8)) THEN
     REPEAT CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (rd32 (off + 32)) THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[S2N_RD32_LT];
       REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
       FIRST [FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                    FIRST_ASSUM ACCEPT_TAC)]]) (asl,w);;

(* the atoms of a list with many assumptions: no ASM_ARITH_TAC *)
let S2N_IKC_ATOM2_TAC : tactic =
  FIRST [(DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_CONN THEN
          FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
                 FIRST_ASSUM(fun th -> MP_TAC th THEN ARITH_TAC)]) THEN NO_TAC;
         S2N_IKC_PTR_TAC THEN NO_TAC;
         S2N_IKC_KNOWN_ATOM_TAC THEN NO_TAC];;

(* the stuffer `in` is a view of buffer_in after the header *)
let S2N_IKC_ZC_IN_RANGE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (ind:int64) (bd:int64) bsz insz irc iwc.
     irc <= iwc /\ iwc <= insz /\ bsz < 2 EXP 32 /\
     (ind = word 0 ==> insz = 0) /\
     (ind = word 0 \/ ind = word_add bd (word 5) /\ insz + 5 <= bsz) /\
     (bd = word 0 ==> bsz = 0) /\ s2n_ikc_blk_ok conn L bd bsz
     ==> iwc - irc = 0 \/
         EX (contained (word_add ind (word irc),iwc - irc))
            (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN SUBGOAL_THEN `insz = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ASM_REWRITE_TAC[S2N_WORD_ADD_NEST] THEN
    MATCH_MP_TAC S2N_IKC_ZC_RANGE_OFF THEN EXISTS_TAC `bsz:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_IKC_ZC_FPL_PENDING_IN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms
    (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_pending_in conn s)`,
  REPEAT GEN_TAC THEN S2N_IKC_FACTS_TAC THEN
  (SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1660)))
                     (s:armstate)) <= 5` ASSUME_TAC THENL
    [MAP_EVERY UNDISCH_TAC
      [`val(read (memory :> bytes32 (word_add conn (word 1660))) (s:armstate))
        <= val(read (memory :> bytes32 (word_add conn (word 1664))) s)`;
       `val(read (memory :> bytes32 (word_add conn (word 1664))) (s:armstate))
        <= val(read (memory :> bytes32 (word_add conn (word 1640))) s)`;
       `val(read (memory :> bytes32 (word_add conn (word 1640))) (s:armstate))
        = 5`] THEN ARITH_TAC;
     ALL_TAC]) THEN
  REWRITE_TAC[s2n_fpl_pending_in; S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS;
              S2N_IKC_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_IKC_ATOM2_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[S2N_IKC_ZC_CONS; S2N_IKC_ZC_NIL] THENL
     [MATCH_MP_TAC S2N_IKC_ZC_IN_RANGE THEN
      MAP_EVERY EXISTS_TAC
       [`read (memory :> bytes64 (word_add conn (word 1672))) s`;
        `val(read (memory :> bytes32 (word_add conn (word 1680))) s)`;
        `val(read (memory :> bytes32 (word_add conn (word 1720))) s)`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1744)))
                          (s:armstate))` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[S2N_RD32_LT];
        REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                     FIRST_ASSUM ACCEPT_TAC)]];
      S2N_IKC_RANGE_ATOM_TAC]]);;

let S2N_IKC_ZC_RANGE0 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (d:int64) size wc.
     wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_ikc_blk_ok conn L d size
     ==> wc = 0 \/
         EX (contained (d,wc)) (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `d:int64`;
                `size:num`; `0`; `wc:num`] S2N_IKC_ZC_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    REWRITE_TAC[WORD_ADD_0; SUB_0]]);;

let S2N_IKC_ZC_FPL_OUT = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms
    (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_out conn s)`,
  REPEAT GEN_TAC THEN S2N_IKC_FACTS_TAC THEN
  REWRITE_TAC[s2n_fpl_out; S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS;
              S2N_IKC_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_IKC_ATOM2_TAC; S2N_IKC_RANGE_ATOM_TAC]);;

(* ========================================================================= *)
(* The session id, the certificates, the policy, the hello                   *)
(* ========================================================================= *)

let S2N_IKC_ZC_FPL_SID = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (ms:(byte list)list)
    (s:armstate).
     s2n_int_sid conn ms s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_sid conn ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ch:tls_client_hello`
    ASSUME_TAC) (ISPEC `tls_ms_ch ms` (cases "option")) THENL
   [ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKC_ZC_CONS;
                    S2N_IKC_ZC_NIL] THEN
    S2N_IKC_ATOM_TAC;
    ASM_CASES_TAC `ms:(byte list)list = []` THENL
     [UNDISCH_TAC `tls_ms_ch ms = SOME (ch:tls_client_hello)` THEN
      ASM_REWRITE_TAC[tls_ms_ch; tls_last_dec; distinctness "option"];
      UNDISCH_TAC `s2n_int_sid conn ms (s:armstate)` THEN
      ASM_REWRITE_TAC[s2n_int_sid; tls_opt_all] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKC_ZC_CONS;
                      S2N_IKC_ZC_NIL] THEN
      CONJ_TAC THENL
       [S2N_IKC_ATOM_TAC;
        DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_CONN THEN
        DISJ1_TAC THEN
        MP_TAC(SPECL [`word_add (conn:int64) (word
          s2n_connection__session_id_len)`;
                      `s:armstate`] S2N_RD8_LT) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC]]]);;

let S2N_IKC_ZC_ITLIST = prove
 (`!(f:A->(int64#num)list) pc ka kl io iol (conn:int64)
    (L:(int64#num)list) (l:A list).
     (!p. MEM p l ==> s2n_ikc_zc pc ka kl io iol conn L (f p))
     ==> s2n_ikc_zc pc ka kl io iol conn L
           (ITLIST (\x acc. APPEND (f x) acc) l ([]:(int64#num)list))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST; S2N_IKC_ZC_NIL] THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_IKC_ZC_APPEND] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[]]);;

let S2N_IKC_ZC_MAP_LIST = prove
 (`!(f:A->int64#num) pc ka kl io iol (conn:int64)
    (L:(int64#num)list) (l:A list).
     (!p. MEM p l
          ==> SND (f p) = 0 \/
              EX (contained (f p))
                 (s2n_ikc_zone pc ka kl io iol conn L))
     ==> s2n_ikc_zc pc ka kl io iol conn L (MAP f l)`,
  GEN_TAC THEN REPEAT GEN_TAC THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; MAP; S2N_IKC_ZC_NIL] THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_IKC_ZC_CONS] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[]]);;

(* the fields of the default certificates *)
let S2N_IKC_ZC_FPL_CFGOK_CERTS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv
    (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_cfgok_certs conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS) THEN
  REWRITE_TAC[s2n_fpl_cfgok_certs; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
    `\p:num#int64. s2n_cfgok_cert_fields p (s:armstate)`
    S2N_IKC_ZC_ITLIST)) THEN
  X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
               S2N_CFG_REL_CERT_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_cfgok_cert_fields; LET_DEF; LET_END_DEF; S2N_IKC_ZC_CONS;
              S2N_IKC_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_IKC_ZC_MEM2 THEN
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

let S2N_IKC_ZC_FPL_CFG_OK = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv
    (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_cfg_ok pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_ikc_zc pc ka kl io iol (conn:int64) (L:(int64#num)list)
      (s2n_fpl_cfgok_certs conn (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `cfg:tls_cfg`; `ms:(byte list)list`;
                  `pkv:num->int64->num option`; `s:armstate`]
                 S2N_IKC_ZC_FPL_CFGOK_CERTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS o
    check (fun th -> ikc_head_is "s2n_ikc_pkg" (concl th))) THEN
  REWRITE_TAC[s2n_fpl_cfg_ok; s2n_fpl_cfgok_c; s2n_fpl_pol; s2n_fpl_polbase;
              s2n_fpl_env; S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS; S2N_IKC_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKC_ATOM_TAC]);;

let S2N_IKC_ZC_NULL_REGION = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) n.
     n <= 4096
     ==> n = 0 \/
         EX (contained (word 0:int64,n))
            (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT STRIP_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_KNOWN THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
   [REWRITE_TAC[s2n_negw_known; MEM];
    MP_TAC(ISPECL [`word 0:int64`; `0`; `n:num`; `4096`]
                  S2N_NEGW_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC]]);;

(* a pointer to a curve of the policy, or NULL: the region of its code *)
let S2N_IKC_ZC_CURVE_PTR = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0
    (s:armstate) (p:int64) (j:num).
     s2n_ikc_pkg pc ka kl io iol cfg ms0 conn L s /\
     (p = word 0 \/
      j < LENGTH (s2n_pol_curve_list conn s) /\
      p = EL j (s2n_pol_curve_list conn s))
     ==> 2 = 0 \/
         EX (contained (p,2)) (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC S2N_IKC_ZC_NULL_REGION THEN
    ARITH_TAC;
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC S2N_IKC_ZC_NULL_REGION THEN ARITH_TAC;
      FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS o
        check (fun th -> ikc_head_is "s2n_ikc_pkg" (concl th))) THEN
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
      MATCH_MP_TAC S2N_IKC_ZC_MEM2 THEN
      EXISTS_TAC `s2n_pol_regions (conn:int64) (s:armstate)` THEN
      EXISTS_TAC `p:int64` THEN EXISTS_TAC `8` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL [`p:int64`; `0`; `2`; `8`] S2N_NEGW_CONTAINED_OFF) THEN
        REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC]]]]);;

let ikc_fresh_curve_tac : tactic =
  FIRST (map (fun j ->
    MATCH_MP_TAC S2N_IKC_ZC_CURVE_PTR THEN
    MAP_EVERY EXISTS_TAC [`cfg:tls_cfg`; `ms0:(byte list)list`;
                          `s:armstate`; mk_small_numeral j] THEN
    ASM_REWRITE_TAC[] THEN NO_TAC) [0;1;2;3]);;

let S2N_IKC_ZC_FPL_FRESH = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0 ms
    (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms0 conn L s /\
     s2n_int_fresh conn ms s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_fresh conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC(S2N_IKC_PKG_FACTS
    (ASSUME `s2n_ikc_pkg pc ka kl io iol (cfg:tls_cfg)
               (ms0:(byte list)list) (conn:int64)
               (L:(int64#num)list) (s:armstate)`)) THEN
  MP_TAC(MATCH_MP S2N_FRESH_CURVE_PTRS
    (ASSUME `s2n_int_fresh (conn:int64) (ms:(byte list)list)
                           (s:armstate)`)) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_fresh; s2n_fpl_fresh_c; s2n_fpl_fresh_sni;
              s2n_fpl_fresh_curves; s2n_fpl_pol; s2n_fpl_polbase; MAP;
              S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS; S2N_IKC_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ikc_fresh_curve_tac; S2N_IKC_ATOM_TAC]);;

let S2N_IKC_ZC_FPL_HEAP_INT = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv
    (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> s2n_ikc_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_heap_int cfg conn ms s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_IKC_PKG_FACTS o
    check (fun th -> ikc_head_is "s2n_ikc_pkg" (concl th))) THEN
  SUBGOAL_THEN
   `s2n_ikc_zc pc ka kl io iol (conn:int64) (L:(int64#num)list)
      (s2n_fp_foreign (cfg:tls_cfg) conn (ms:(byte list)list)
         (s:armstate))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_foreign; S2N_IKC_ZC_APPEND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(MP(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
    `iol:num`; `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
    `ms:(byte list)list`; `s:armstate`] S2N_IKC_ZC_FPL_MAP)
    (ASSUME `s2n_ikc_pkg pc ka kl io iol (cfg:tls_cfg)
               (ms:(byte list)list) (conn:int64)
               (L:(int64#num)list) (s:armstate)`)) THEN
  REWRITE_TAC[s2n_fpl_heap_int; LET_DEF; LET_END_DEF; S2N_IKC_ZC_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_IKC_FIELDS_TAC [s2n_fpl_hi_c; s2n_fpl_hi_stuffer];
    (* the roots *)
    REWRITE_TAC[s2n_fpl_roots; LET_DEF; LET_END_DEF; S2N_IKC_ZC_NIL;
                S2N_IKC_ZC_CONS; S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKC_ATOM_TAC];
    (* the map *)
    ASM_REWRITE_TAC[];
    (* the slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKC_ATOM_TAC];
    (* the private key slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
      `\p:num#int64. (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key),8)`
      S2N_IKC_ZC_MAP_LIST)) THEN
    X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                  `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
                 S2N_CFG_REL_CERT_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[SND] THEN
    MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)`;
                  `SND (p:num#int64)`; `(s2n_cert_chain_and_key_size:num)`;
                  `word_add (SND (p:num#int64))
                     (word s2n_cert_chain_and_key__private_key):int64`;
                  `8`] S2N_IKC_ZC_MEM2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    (* the certificates of cfg_rel *)
    MATCH_MP_TAC S2N_IKC_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FP_CERTS_IN_CFG_REL];
    (* the foreign regions *)
    ASM_REWRITE_TAC[]]);;

let S2N_IKC_ZC_BLOCK = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num) (d:int64) n.
     ~(conn = word 0) /\ ~(hd = word 0) /\ MEM (d,n) (live h) /\
     s2n_ikc_blk_ok conn (FILTER (\b. ~(b = (hd,hs))) (live h)) d n
     ==> n = 0 \/
         EX (contained (d,n))
            (s2n_ikc_zone pc ka kl io iol conn
               (FILTER (\b. ~(b = (hd,hs))) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_IKC_ZONE_LIVE THEN EXISTS_TAC `(d:int64,n:num)` THEN
  REWRITE_TAC[CONTAINED_REFL] THEN
  ASM_CASES_TAC `d:int64 = word 0` THENL
   [ASM_REWRITE_TAC[MEM_FILTER; PAIR_EQ] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `s2n_ikc_blk_ok conn (FILTER (\b. ~(b = (hd:int64,hs:num)))
                   ((live:H->(int64#num)list) (h:H))) d n` THEN
    ASM_REWRITE_TAC[s2n_ikc_blk_ok] THEN MESON_TAC[]]);;

let S2N_IKC_ZC_FPL_CH = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num) cfg ms0 ms (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms0 conn
       (FILTER (\b. ~(b = (hd,hs))) (live h)) s /\
     s2n_int_ch conn live h ms s /\ ~(conn = word 0) /\ ~(hd = word 0)
     ==> s2n_ikc_zc pc ka kl io iol conn
           (FILTER (\b. ~(b = (hd,hs))) (live h)) (s2n_fpl_ch conn ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_ch; S2N_IKC_ZC_APPEND; S2N_IKC_ZC_CONS;
              S2N_IKC_ZC_NIL; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_IKC_ATOM_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[S2N_IKC_ZC_NIL; S2N_IKC_ZC_CONS] THEN
  FIRST_ASSUM(fun fact -> if is_neg(concl fact) then
    FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_ch" th then
       MAP_EVERY ASSUME_TAC
         (CONJUNCTS (REWRITE_RULE [s2n_int_ch; LET_DEF; LET_END_DEF; fact]
                       th))
       else NO_TAC) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if ikc_head_is "s2n_ikc_pkg" (concl th) then
    ASSUME_TAC(find (fun t -> ikc_head_is "s2n_ikc_blk_ok" (concl t))
                 (S2N_IKC_PKG_FACTS th)) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if ikc_head_is "s2n_ikc_blk_ok" (concl th) then
    ASSUME_TAC(REWRITE_RULE
      [ASSUME `val (read (memory :> bytes32
                 (word_add conn (word 2760))) (s:armstate)) =
               LENGTH (LAST (FILTER (\m. ~(m = []) /\
                 HD m = tls_msg_client_hello) (ms:(byte list)list))) - 4`]
      th) else NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
    `conn:int64`; `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
    `read (memory :> bytes64 (word_add conn (word 2752))) (s:armstate)`;
    `LENGTH (LAST (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
       (ms:(byte list)list))) - 4`] S2N_IKC_ZC_BLOCK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let S2N_IKC_LIVE_ATOM_TAC (blk:term) : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKC_ZONE_LIVE THEN EXISTS_TAC blk THEN
  REWRITE_TAC[CONTAINED_REFL; PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

let S2N_IKC_ZC_FPL_HASHES = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0
    mds mdr P ms fl (s:armstate).
     s2n_ikc_pkg pc ka kl io iol cfg ms0 conn L s /\
     s2n_int_hashes pc mds mdr ka kl P conn ms fl s
     ==> s2n_ikc_zc pc ka kl io iol conn L (s2n_fpl_hashes pc ka kl conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC(S2N_IKC_PKG_FACTS
    (ASSUME `s2n_ikc_pkg pc ka kl io iol (cfg:tls_cfg)
               (ms0:(byte list)list) (conn:int64)
               (L:(int64#num)list) (s:armstate)`)) THEN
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
              S2N_IKC_ZC_APPEND; S2N_IKC_ZC_CONS; S2N_IKC_ZC_NIL;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         S2N_IKC_LIVE_ATOM_TAC
           `(read (memory :> bytes64 (word_add conn (word 1912)))
               (s:armstate),496)` THEN NO_TAC;
         S2N_IKC_ATOM_TAC]);;

(* ========================================================================= *)
(* Agreement for the five stuffers without handshake.io                      *)
(* ========================================================================= *)

let S2N_IKC_AGREE_BUFS5 = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_bufs conn) s s'
     ==> (s2n_hsl_int_bufs_nohio conn live h s' <=>
          s2n_hsl_int_bufs_nohio conn live h s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_bufs; s2n_fp_stuffer]
   [s2n_hsl_int_bufs_nohio; s2n_int_stuffer; ALL] []);;

(* ========================================================================= *)
(* The window is apart from the zone                                         *)
(* ========================================================================= *)

(* a region apart from the pieces of the connection, the known regions     *)
(* and the live blocks of L other than the connection is apart from the    *)
(* zone                                                                    *)
let S2N_IKC_ZONE_APART_GEN2 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (w:int64#num).
     ALL (nonoverlapping w) (s2n_ikc_cpieces conn) /\
     ALL (nonoverlapping w) (s2n_negw_known pc ka kl io iol) /\
     ALL (nonoverlapping w)
         (FILTER (\b. ~(b = (conn,s2n_connection_size))) L)
     ==> ALL (nonoverlapping w) (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikc_zone; ALL_APPEND] THEN
  CONV_TAC TAUT);;

(* a region apart from the connection *)
let S2N_IKC_ZONE_APART_GEN = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (w:int64#num).
     nonoverlapping w (conn,s2n_connection_size) /\
     ALL (nonoverlapping w) (s2n_negw_known pc ka kl io iol) /\
     ALL (nonoverlapping w)
         (FILTER (\b. ~(b = (conn,s2n_connection_size))) L)
     ==> ALL (nonoverlapping w) (s2n_ikc_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_IKC_ZONE_APART_GEN2 THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_ikc_cpieces; ALL] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]];
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]]]);;

(* the sub-list of the live blocks *)
let S2N_IKC_ALL_FILTER_SUB = prove
 (`!(P:int64#num->bool) (live:H->(int64#num)list) (h:H) (bh:int64#num)
    (conn:int64).
     ALL P (FILTER (\b. ~(b = (conn,s2n_connection_size))) (live h))
     ==> ALL P (FILTER (\b. ~(b = (conn,s2n_connection_size)))
                  (FILTER (\b. ~(b = bh)) (live h)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  MESON_TAC[]);;

(* the zone-apartness of the old zone gives that of the new one, for the   *)
(* regions that are apart from the connection                              *)
let S2N_IKC_ZF_OLD = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (bh:int64#num) (WW:(int64#num)list).
     s2n_zf pc ka kl io iol conn live h WW /\
     ALL (\w. nonoverlapping w (conn,s2n_connection_size)) WW
     ==> s2n_ikc_zf pc ka kl io iol conn
           (FILTER (\b. ~(b = bh)) (live h)) WW`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_zf; s2n_ikc_zf; GSYM ALL_MEM] THEN
  STRIP_TAC THEN X_GEN_TAC `w:int64#num` THEN DISCH_TAC THEN
  REWRITE_TAC[ALL_MEM; ETA_AX] THEN
  MATCH_MP_TAC S2N_IKC_ZONE_APART_GEN THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:int64#num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:int64#num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ALL_MEM; ETA_AX] THEN
  REWRITE_TAC[s2n_negw_zone; ALL_APPEND] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_IKC_ALL_FILTER_SUB THEN ASM_REWRITE_TAC[]);;

(* the first bytes of the blob of handshake.io are apart from the zone *)
let S2N_IKC_ZF_B = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num) m.
     PAIRWISE nonoverlapping (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     MEM (hd,hs) (live h) /\ ~(hd = conn) /\ m <= hs /\ hs < 2 EXP 64 /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_negw_known pc ka kl io iol))
         (live h)
     ==> ALL (nonoverlapping (hd,m))
           (s2n_ikc_zone pc ka kl io iol conn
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
  MATCH_MP_TAC S2N_IKC_ZONE_APART_GEN THEN REPEAT CONJ_TAC THENL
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

(* the cursors of the stuffer handshake.io are apart from the zone *)
let S2N_IKC_ZF_A = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num).
     PAIRWISE nonoverlapping (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     ALL (\x. nonoverlapping x (conn,s2n_connection_size))
         (s2n_negw_known pc ka kl io iol)
     ==> ALL (nonoverlapping (word_add conn (word 1900),8))
           (s2n_ikc_zone pc ka kl io iol conn
              (FILTER (\b. ~(b = (hd,hs))) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_IKC_ZONE_APART_GEN2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_ikc_cpieces; ALL] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`conn:int64`; `1900`; `8`; `0`; `1900`]
               S2N_NONOV_OFFSETS) THEN
      REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC];
      MP_TAC(SPECL [`conn:int64`; `1900`; `8`; `1908`; `2372`]
               S2N_NONOV_OFFSETS) THEN
      ANTS_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC]];
    MATCH_MP_TAC S2N_ALL_NONOV_R THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_IKC_ALL_FILTER_SUB THEN
    MATCH_MP_TAC S2N_ZONE_FILTER_CONN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV]);;

(* the window: the stack and the TLS block (WW) and what the handler of    *)
(* the change_cipher_spec record writes in handshake.io                     *)
let S2N_IKC_ZF_CORE = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num) m (WW:(int64#num)list).
     s2n_zf pc ka kl io iol conn live h WW /\
     ALL (\w. nonoverlapping w (conn,s2n_connection_size)) WW /\
     PAIRWISE nonoverlapping (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     MEM (hd,hs) (live h) /\ ~(hd = conn) /\ m <= hs /\ hs < 2 EXP 64 /\
     ALL (\x. nonoverlapping x (conn,s2n_connection_size))
         (s2n_negw_known pc ka kl io iol) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_negw_known pc ka kl io iol))
         (live h)
     ==> s2n_ikc_zf pc ka kl io iol conn
           (FILTER (\b. ~(b = (hd,hs))) (live h))
           (APPEND WW [(hd,m); (word_add conn (word 1900),8)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `(hd:int64,hs:num)`; `WW:(int64#num)list`] S2N_IKC_ZF_OLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `hd:int64`; `hs:num`; `m:num`] S2N_IKC_ZF_B) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `hd:int64`; `hs:num`] S2N_IKC_ZF_A) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  UNDISCH_TAC `s2n_ikc_zf pc ka kl io iol (conn:int64)
      (FILTER (\b. ~(b = (hd:int64,hs:num))) ((live:H->(int64#num)list) h))
      (WW:(int64#num)list)` THEN
  REWRITE_TAC[s2n_ikc_zf; ALL_APPEND; ALL] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The facts of the environment that the window needs                        *)
(* ========================================================================= *)

let S2N_IKC_ENV_FACTS_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let hyp = mk_conj(env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  let concl_ =
    `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h) /\
     ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
         (s2n_negw_known pc ka kl io iol) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_negw_known pc ka kl io iol))
         (live h)` in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let S2N_IKC_ENV_FACTS = prove(S2N_IKC_ENV_FACTS_STMT,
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
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Transfer of the parts to a state that agrees outside the                  *)
(* window                                                                    *)
(* ========================================================================= *)

(* the window ===== *)

(* the lemma  zf /\ agreeW /\ facts /\ P s ==> P s'  for a part P with an    *)
(* agreement lemma and a classification lemma for the zone of the window     *)
let s2n_ikc_xf_build (alem:thm) (zlem:thm) : thm =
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
  let zf = list_mk_icomb "s2n_ikc_zf" (zargs @ [w]) in
  let agw = list_mk_icomb "s2n_negw_agree" [w; s; s'] in
  let ant = list_mk_conj ([zf; agw] @ zants1 @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and agw_th = el 1 facts in
  let zca = ISPECL (zargs @ [w; r; s; s']) S2N_IKC_ZC_AGREE in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th agw_th)) in
  let eq_th = MP a ag_th in
  let res = if use_eq then EQ_MP (SYM eq_th) (last facts)
            else MP eq_th (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

let s2n_ikc_xf_table : (string * thm) list ref = ref [];;

let () =
  s2n_ikc_xf_table := map (fun (n,a,z) -> (n, s2n_ikc_xf_build a z))
   ["s2n_srv_env", S2N_AGREE_ENV, S2N_IKC_ZC_FPL_ENV;
    "s2n_srv_fields_in", S2N_AGREE_FIELDS_IN, S2N_IKC_ZC_FPL_FIELDS;
    "s2n_srv_pending_in_h", S2N_AGREE_PENDING_IN_H,
      S2N_IKC_ZC_FPL_PENDING_IN;
    "s2n_srv_cb", S2N_AGREE_CB, S2N_IKC_ZC_FPL_CB;
    "s2n_cfg_rel", S2N_AGREE_CFG_REL, S2N_IKC_ZC_FPL_CFG_REL;
    "s2n_cfg_ok", S2N_AGREE_CFG_OK, S2N_IKC_ZC_FPL_CFG_OK;
    "s2n_srv_out", S2N_AGREE_OUT, S2N_IKC_ZC_FPL_OUT;
    "s2n_rel_rec", S2N_AGREE_REL_REC, S2N_IKC_ZC_FPL_REL_REC;
    "s2n_hsl_int_bufs_nohio", S2N_IKC_AGREE_BUFS5, S2N_IKC_ZC_FPL_BUFS5;
    "s2n_int_sid", S2N_AGREE_SID, S2N_IKC_ZC_FPL_SID;
    "s2n_int_ch", S2N_AGREE_CH, S2N_IKC_ZC_FPL_CH;
    "s2n_int_misc", S2N_AGREE_MISC, S2N_IKC_ZC_FPL_MISC;
    "s2n_int_hashes", S2N_AGREE_HASHES, S2N_IKC_ZC_FPL_HASHES;
    "s2n_int_secrets", S2N_AGREE_SECRETS, S2N_IKC_ZC_FPL_SECRETS;
    "s2n_int_choice", S2N_AGREE_CHOICE, S2N_IKC_ZC_FPL_CHOICE;
    "s2n_int_aead", S2N_AGREE_AEAD, S2N_IKC_ZC_FPL_AEAD;
    "s2n_int_kex", S2N_AGREE_KEX, S2N_IKC_ZC_FPL_KEX;
    "s2n_int_heap", S2N_AGREE_HEAP_INT, S2N_IKC_ZC_FPL_HEAP_INT;
    "s2n_int_fresh", S2N_AGREE_FRESH, S2N_IKC_ZC_FPL_FRESH;
    "s2n_int_suite", S2N_AGREE_SUITE, S2N_IKC_ZC_FPL_SUITE;
    "s2n_int_scheme", S2N_AGREE_SCHEME, S2N_IKC_ZC_FPL_SCHEME;
    "s2n_int_out", S2N_AGREE_INT_OUT, S2N_IKC_ZC_FPL_INT_OUT;
    "s2n_int_map", S2N_AGREE_MAP, S2N_IKC_ZC_FPL_MAP;
    "s2n_srv_heap", S2N_AGREE_HEAP, S2N_IKC_ZC_FPL_HEAP];;

(* the ties of the callbacks' region *)
let S2N_IKC_XF_TIE = s2n_ikc_xf_build S2N_AGREE_TIE S2N_IKC_ZC_FPL_IO;;

let S2N_IKC_XFER_ANY_TAC : tactic =
  fun (asl,w) ->
    let (h,_) = strip_comb w in
    let name = (try fst(dest_const h)
                with Failure _ -> failwith "S2N_IKC_XFER_ANY_TAC: head") in
    let xf = (try assoc name !s2n_ikc_xf_table
              with Failure _ ->
                failwith ("S2N_IKC_XFER_ANY_TAC: no lemma for " ^ name)) in
    S2N_XFER_TAC xf (asl,w);;
