(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ZONE WITH HOLES: THE PARTS OF THE INVARIANT ARE BLIND TO A WINDOW     *)
(* WITH REGIONS INSIDE THE CONNECTION AND THE BLOCKS IT OWNS.                *)
(*                                                                           *)
(* The blindness lemmas of the write and read passes say that a part J of    *)
(* the invariant (the part that the function does not describe) holds at     *)
(* every state s' that agrees with the entry state s outside a window W of   *)
(* regions that the function writes. The method of s2n_inv_zone.ml and       *)
(* s2n_inv_xfer.ml needs W apart from the ZONE: the connection but the flag  *)
(* and the event, the known regions (the first page, the image, its data,    *)
(* (ka,kl), (io,iol)) and the live blocks other than the connection. A       *)
(* window with a region INSIDE the zone (a field of the connection, a part   *)
(* of a block that the connection owns) needs a zone with HOLES, which this  *)
(* file defines for any list of holes.                                       *)
(*                                                                           *)
(* s2n_ikh_zone conn CP K L: the pieces of the connection CP (a list of      *)
(* (offset,length) pairs: the complement in the connection of the fields     *)
(* that are holes), the known regions K, and the blocks L other than the     *)
(* connection. L is meant to be the live blocks without the hole blocks,     *)
(* FILTER (\b. ~(MEM b HB)) (live h), where HB lists the owned blocks that   *)
(* the window is in (the blob of handshake.io, the block of buffer_in).      *)
(* s2n_ikh_zc is the classification of a read set (every region is empty or  *)
(* inside a piece of the zone), s2n_ikh_zf says that a window is apart from  *)
(* the zone. S2N_IKH_ZC_AGREE: a read set inside the zone has the same       *)
(* contents at two states that agree outside a window apart from the zone.   *)
(* S2N_IKH_ZC_AGREE_RIO is the variant for the statements of the read driver *)
(* (s2n_rio_blind), where the states agree outside the window except on the  *)
(* free bytes of the allocator.                                              *)
(*                                                                           *)
(* The classification lemmas of the parts (the read set of each part is in   *)
(* the zone) are generated for each zone from templates in s2n_ikh_gen.ml.   *)
(* They use the package s2n_ikh_pkg of facts about the blocks that the       *)
(* connection points to, derived from the heap part of the invariant         *)
(* (S2N_IKH_PKG_OF) when every hole is an owned block that is apart from the *)
(* blocks that the other fields of the connection point to and from the      *)
(* foreign regions (s2n_ikh_apart).                                          *)
(*                                                                           *)
(* The window lemmas S2N_IKH_ZF_*: a window is apart from the zone when it   *)
(* is the stack window and the regions of the environment (ZF_OLD, from the  *)
(* coarse zone), a field of the connection that is not in a piece            *)
(* (ZF_FIELD), a region inside a hole block (ZF_HOLE) or inside a known      *)
(* region that is not in K (ZF_KNOWN).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_xfer.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;

(* ========================================================================= *)
(* The zone and its agreement lemmas                                         *)
(* ========================================================================= *)

(* the pieces of the connection that the zone has: (offset,length) pairs *)
let s2n_ikh_pieces = new_definition
 `s2n_ikh_pieces (conn:int64) (CP:(num#num)list) : (int64#num)list =
    MAP (\p. (word_add conn (word (FST p)),SND p)) CP`;;

let s2n_ikh_zone = new_definition
 `s2n_ikh_zone (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
    (L:(int64#num)list) : (int64#num)list =
    APPEND (s2n_ikh_pieces conn CP)
     (APPEND K (FILTER (\b. ~(b = (conn,s2n_connection_size))) L))`;;

let s2n_ikh_zc = new_definition
 `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
    (L:(int64#num)list) (R:(int64#num)list) <=>
    ALL (\r. SND r = 0 \/ EX (contained r) (s2n_ikh_zone conn CP K L)) R`;;

let s2n_ikh_zf = new_definition
 `s2n_ikh_zf (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
    (L:(int64#num)list) (W:(int64#num)list) <=>
    ALL (\w. ALL (nonoverlapping w) (s2n_ikh_zone conn CP K L)) W`;;

let S2N_IKH_ZC_NIL = prove
 (`!conn CP K L. s2n_ikh_zc conn CP K L []`,
  REWRITE_TAC[s2n_ikh_zc; ALL]);;

let S2N_IKH_ZC_CONS = prove
 (`!conn CP K L r R.
     s2n_ikh_zc conn CP K L (CONS r R) <=>
     (SND r = 0 \/ EX (contained r) (s2n_ikh_zone conn CP K L)) /\
     s2n_ikh_zc conn CP K L R`,
  REWRITE_TAC[s2n_ikh_zc; ALL]);;

let S2N_IKH_ZC_APPEND = prove
 (`!conn CP K L A B.
     s2n_ikh_zc conn CP K L (APPEND A B) <=>
     s2n_ikh_zc conn CP K L A /\ s2n_ikh_zc conn CP K L B`,
  REWRITE_TAC[s2n_ikh_zc; ALL_APPEND]);;

(* two states that agree outside W agree on the regions of a list in the *)
(* zone, when W is apart from the zone                                    *)
let S2N_IKH_ZC_AGREE = prove
 (`!conn CP K L (W:(int64#num)list) (R:(int64#num)list) (s:armstate)
    (s':armstate).
     s2n_ikh_zf conn CP K L W /\ s2n_ikh_zc conn CP K L R /\
     s2n_negw_agree W s s'
     ==> s2n_agree R s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_zf; s2n_ikh_zc; s2n_negw_agree] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_AGREE_OUTSIDE THEN
  EXISTS_TAC `W:(int64#num)list` THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_ZONE_ALL THEN
    EXISTS_TAC `s2n_ikh_zone (conn:int64) (CP:(num#num)list)
                  (K:(int64#num)list) (L:(int64#num)list)` THEN
    ASM_REWRITE_TAC[]]);;

(* the states that agree outside W on the bytes that are in a live block  *)
(* or apart from the regions of the allocator (the free bytes of the heap  *)
(* may differ) agree on a region that is in such bytes                      *)
let S2N_IKH_AGREE_REGION_RIO = prove
 (`!(r:int64#num) (W:(int64#num)list) (regions:(int64#num)list)
    (lv:(int64#num)list) (s:armstate) (s':armstate).
     (!a:int64. ALL (nonoverlapping (a,1)) W /\
                (ALL (nonoverlapping (a,1)) regions \/
                 EX (contained (a,1)) lv)
                ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)
     /\ ALL (\w. nonoverlapping w r) W /\
     (ALL (nonoverlapping r) regions \/ EX (contained r) lv)
     ==> read (memory :> bytes r) s' = read (memory :> bytes r) s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `word_add (a:int64) (word (i:num))`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\w:int64#num. nonoverlapping w (a:int64,n:num)`;
                     `nonoverlapping (word_add (a:int64) (word (i:num)),1)`;
                     `W:(int64#num)list`] ALL_MONO_LIST) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:int64#num` THEN BETA_TAC THEN
        DISCH_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
        EXISTS_TAC `(a:int64),(n:num)` THEN ASM_SIMP_TAC[CONTAINED_BYTE];
        SIMP_TAC[]];
      FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
       [DISJ1_TAC THEN
        MP_TAC(ISPECL [`nonoverlapping (a:int64,n:num)`;
                       `nonoverlapping (word_add (a:int64) (word (i:num)),1)`;
                       `regions:(int64#num)list`] ALL_MONO_LIST) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:int64#num` THEN
          DISCH_TAC THEN
          MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
          EXISTS_TAC `(a:int64),(n:num)` THEN
          ASM_SIMP_TAC[CONTAINED_BYTE] THEN
          ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[];
          SIMP_TAC[]];
        DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
        EXISTS_TAC `(a:int64,n:num)` THEN ASM_SIMP_TAC[CONTAINED_BYTE]]];
    DISCH_THEN ACCEPT_TAC]);;

(* a region in a piece of a list whose pieces are apart from the regions   *)
(* or in a live block is such a region                                      *)
let S2N_IKH_PIECE_RIO = prove
 (`!(Z:(int64#num)list) (r:int64#num) (regions:(int64#num)list)
    (lv:(int64#num)list).
     ALL (\z. ALL (nonoverlapping z) regions \/ EX (contained z) lv) Z /\
     EX (contained r) Z
     ==> ALL (nonoverlapping r) regions \/ EX (contained r) lv`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`nonoverlapping (h:int64#num)`;
                   `nonoverlapping (r:int64#num)`;
                   `regions:(int64#num)list`] ALL_MONO_LIST) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:int64#num` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `h:int64#num` THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
    EXISTS_TAC `h:int64#num` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the agreement on a list of regions of the zone, for states that agree  *)
(* outside W on the bytes in live blocks or apart from the regions         *)
let S2N_IKH_AGREE_OUTSIDE_RIO = prove
 (`!(W:(int64#num)list) (regions:(int64#num)list) (lv:(int64#num)list)
    (R:(int64#num)list) (s:armstate) (s':armstate).
     (!a:int64. ALL (nonoverlapping (a,1)) W /\
                (ALL (nonoverlapping (a,1)) regions \/
                 EX (contained (a,1)) lv)
                ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)
     /\ ALL (\w. ALL (nonoverlapping w) R) W /\
     ALL (\r. SND r = 0 \/ ALL (nonoverlapping r) regions \/
              EX (contained r) lv) R
     ==> s2n_agree R s s'`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_AGREE_NIL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
       MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL] th))))) THEN
  REWRITE_TAC[S2N_AGREE_CONS] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALL_NONOV_CONS) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `SND (h:int64#num) = 0` THENL
     [POP_ASSUM MP_TAC THEN
      SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; SND] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[S2N_AGREE_BYTES_0];
      MATCH_MP_TAC S2N_IKH_AGREE_REGION_RIO THEN
      MAP_EVERY EXISTS_TAC [`W:(int64#num)list`; `regions:(int64#num)list`;
                            `lv:(int64#num)list`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IKH_ZC_AGREE_RIO = prove
 (`!conn CP K L (W:(int64#num)list) (R:(int64#num)list) (s:armstate)
    (s':armstate) (regions:(int64#num)list) (lv:(int64#num)list).
     s2n_ikh_zf conn CP K L W /\ s2n_ikh_zc conn CP K L R /\
     ALL (\z. ALL (nonoverlapping z) regions \/ EX (contained z) lv)
         (s2n_ikh_zone conn CP K L) /\
     (!a:int64. ALL (nonoverlapping (a,1)) W /\
                (ALL (nonoverlapping (a,1)) regions \/
                 EX (contained (a,1)) lv)
                ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)
     ==> s2n_agree R s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_zf; s2n_ikh_zc] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_IKH_AGREE_OUTSIDE_RIO THEN
  MAP_EVERY EXISTS_TAC [`W:(int64#num)list`; `regions:(int64#num)list`;
                        `lv:(int64#num)list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ZONE_ALL THEN
    EXISTS_TAC `s2n_ikh_zone (conn:int64) (CP:(num#num)list)
                  (K:(int64#num)list) (L:(int64#num)list)` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (\r. SND r = 0 \/ EX (contained r)
                      (s2n_ikh_zone conn CP K L)) (R:(int64#num)list)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[];
      DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_PIECE_RIO THEN
      EXISTS_TAC `s2n_ikh_zone (conn:int64) (CP:(num#num)list)
                    (K:(int64#num)list) (L:(int64#num)list)` THEN
      ASM_REWRITE_TAC[]]]);;

(* the zone is made of regions that are apart from the regions of the      *)
(* allocator or in a live block (the hypothesis of the RIO variant): the   *)
(* pieces are in the connection, which is a live block, the known regions  *)
(* are apart from the regions of the allocator, the blocks of L are live    *)
let S2N_IKH_ZONE_RIO = prove
 (`!conn CP K L (regions:(int64#num)list) (lv:(int64#num)list).
     ALL (\p. FST p + SND p <= s2n_connection_size) CP /\
     MEM (conn,s2n_connection_size) lv /\
     ALL (\k. ALL (nonoverlapping k) regions) K /\
     ALL (\b. MEM b lv) L
     ==> ALL (\z. ALL (nonoverlapping z) regions \/ EX (contained z) lv)
           (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_ikh_zone; ALL_APPEND; s2n_ikh_pieces] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\p. FST p + SND p <= s2n_connection_size) CP` THEN
    SPEC_TAC(`CP:(num#num)list`,`CP:(num#num)list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
      EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    UNDISCH_TAC `ALL (\k. ALL (nonoverlapping k) (regions:(int64#num)list))
                   (K:(int64#num)list)` THEN
    MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `k:int64#num` THEN BETA_TAC THEN
    DISCH_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (\b. MEM b (lv:(int64#num)list))
                   (L:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN REPEAT STRIP_TAC THEN
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
    EXISTS_TAC `x:int64#num` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; CONTAINED_REFL]]]);;

(* ========================================================================= *)
(* Facts about regions that are apart                                        *)
(*                                                                           *)
(* A non-empty region is not equal to a region that it is apart from; a      *)
(* region that is inside a block it is apart from is empty; the facts about  *)
(* the twelve owned regions that are used (the connection and the block of   *)
(* handshake.io, the tenth, are apart from the others).                      *)
(* ========================================================================= *)

(* a non-empty region is not equal to a region that is apart from it *)
let S2N_IKH_NONOV_NE = prove
 (`!(x:int64#num) (y:int64#num).
     nonoverlapping x y /\ ~(SND x = 0) ==> ~(x = y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SND; PAIR_EQ] THEN STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  ASM_MESON_TAC[S2N_CONTAINED_NONEMPTY_OVERLAP; CONTAINED_REFL; SND]);;

(* a non-empty region inside a region that it is apart from is impossible *)
let S2N_IKH_CONTAINED_NONOV = prove
 (`!(r:int64#num) (b:int64#num).
     contained r b /\ nonoverlapping r b ==> SND r = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int64#num`; `b:int64#num`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ASM_CASES_TAC `SND(r:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* the facts about the twelve owned regions that are used: the connection *)
(* and handshake.io (the tenth) are apart from the others                  *)
let S2N_IKH_PW12 = prove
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

(* ========================================================================= *)
(* Base lemmas of the zone                                                   *)
(*                                                                           *)
(* A region inside a piece, a known region or a live block is in the zone;   *)
(* the ranges inside the blob of a stuffer; the classification of lists      *)
(* built from other lists.                                                   *)
(* ========================================================================= *)

let S2N_IKH_ZC_SUB = prove
 (`!conn CP K L (r:int64#num) (b:int64#num).
     contained r b /\
     (SND b = 0 \/ EX (contained b) (s2n_ikh_zone conn CP K L))
     ==> SND r = 0 \/ EX (contained r) (s2n_ikh_zone conn CP K L)`,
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

let S2N_IKH_ZONE_LIVE = prove
 (`!conn CP K L (b:int64#num) (r:int64#num).
     MEM b L /\ ~(b = (conn,s2n_connection_size)) /\ contained r b
     ==> EX (contained r) (s2n_ikh_zone conn CP K L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_ikh_zone; S2N_EX_APPEND] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[MEM_FILTER]);;

let S2N_IKH_ZONE_KNOWN = prove
 (`!conn CP K L (b:int64#num) (r:int64#num).
     MEM b K /\ contained r b
     ==> EX (contained r) (s2n_ikh_zone conn CP K L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_ikh_zone; S2N_EX_APPEND] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]);;

(* a field of the connection that is inside a piece of the zone *)
let S2N_IKH_EX_PIECES = prove
 (`!(P:int64#num->bool) (f:num#num->int64#num) (CP:(num#num)list).
     EX P (MAP f CP) <=> EX (\p. P (f p)) CP`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[EX; MAP]);;

let S2N_IKH_ZONE_CONN = prove
 (`!conn CP K L k n.
     EX (\p. FST p <= k /\ k + n <= FST p + SND p /\
             FST p + SND p <= s2n_connection_size) CP
     ==> EX (contained (word_add conn (word k),n))
            (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_ikh_zone; S2N_EX_APPEND; s2n_ikh_pieces;
              S2N_IKH_EX_PIECES] THEN
  DISCH_THEN(fun th -> DISJ1_TAC THEN MP_TAC th) THEN
  SPEC_TAC(`CP:(num#num)list`,`CP:(num#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF2 THEN
    ASM_ARITH_TAC;
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IKH_ZONE_PTR_FIELD = prove
 (`!conn CP K L (p:int64) sz k n.
     k + n <= 4096 /\ k + n <= sz /\ sz < 2 EXP 64 /\ ~(sz =
       s2n_connection_size) /\
     (p = word 0 \/ MEM (p,sz) L) /\ MEM (word 0:int64,4096) K
     ==> EX (contained (word_add p (word k),n))
            (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC S2N_IKH_ZONE_KNOWN THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC S2N_IKH_ZONE_LIVE THEN EXISTS_TAC `(p:int64,sz:num)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN ASM_REWRITE_TAC[]]);;

let s2n_ikh_blk_ok = new_definition
 `s2n_ikh_blk_ok (conn:int64) (L:(int64#num)list) (d:int64) (size:num) <=>
    d = word 0 \/ size = 0 \/
    MEM (d,size) L /\ ~((d,size) = (conn,s2n_connection_size))`;;

let S2N_IKH_ZC_SUBLIST = prove
 (`!conn CP K L F R.
     s2n_ikh_zc conn CP K L F /\ ALL (\r. MEM r F) R
     ==> s2n_ikh_zc conn CP K L R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_zc; GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_IKH_ZC_MEM = prove
 (`!conn CP K L (R:(int64#num)list) (b:int64#num) (r:int64#num).
     s2n_ikh_zc conn CP K L R /\ MEM b R /\ contained r b
     ==> SND r = 0 \/ EX (contained r) (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_zc; GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_IKH_ZC_SUB THEN EXISTS_TAC `b:int64#num` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[]]);;

let S2N_IKH_ZC_MEM2 = prove
 (`!conn CP K L (R:(int64#num)list) (c:int64) (m:num) (a:int64) (n:num).
     s2n_ikh_zc conn CP K L R /\ MEM (c,m) R /\ contained (a,n) (c,m)
     ==> n = 0 \/ EX (contained (a,n)) (s2n_ikh_zone conn CP K L)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `CP:(num#num)list`; `K:(int64#num)list`;
                `L:(int64#num)list`; `R:(int64#num)list`; `(c:int64,m:num)`;
                `(a:int64,n:num)`] S2N_IKH_ZC_MEM) THEN
  ASM_REWRITE_TAC[SND]);;

let S2N_IKH_ZC_ITLIST = prove
 (`!(f:A->(int64#num)list) conn CP K L (l:A list).
     (!p. MEM p l ==> s2n_ikh_zc conn CP K L (f p))
     ==> s2n_ikh_zc conn CP K L
           (ITLIST (\x acc. APPEND (f x) acc) l ([]:(int64#num)list))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST; S2N_IKH_ZC_NIL] THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_IKH_ZC_APPEND] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[]]);;

let S2N_IKH_ZC_MAP_LIST = prove
 (`!(f:A->int64#num) conn CP K L (l:A list).
     (!p. MEM p l
          ==> SND (f p) = 0 \/
              EX (contained (f p)) (s2n_ikh_zone conn CP K L))
     ==> s2n_ikh_zc conn CP K L (MAP f l)`,
  GEN_TAC THEN REPEAT GEN_TAC THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; MAP; S2N_IKH_ZC_NIL] THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_IKH_ZC_CONS] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[]]);;

let S2N_IKH_ZC_NULL_REGION = prove
 (`!conn CP K L n.
     n <= 4096 /\ MEM (word 0:int64,4096) K
     ==> n = 0 \/
         EX (contained (word 0:int64,n)) (s2n_ikh_zone conn CP K L)`,
  REPEAT STRIP_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_KNOWN THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`word 0:int64`; `0`; `n:num`; `4096`]
                S2N_NEGW_CONTAINED_OFF) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    DISCH_THEN ACCEPT_TAC]);;

(* ranges inside the blob of a stuffer *)
let S2N_IKH_ZC_RANGE = prove
 (`!conn CP K L (d:int64) size rc wc.
     rc <= wc /\ wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_ikh_blk_ok conn L d size
     ==> wc - rc = 0 \/
         EX (contained (word_add d (word rc),wc - rc))
            (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_blk_ok] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `size = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    DISJ1_TAC THEN ASM_ARITH_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_LIVE THEN
    EXISTS_TAC `(d:int64,size:num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2 EXP 32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]]);;

let S2N_IKH_ZC_RANGE_OFF = prove
 (`!conn CP K L (d:int64) size k rc wc.
     rc <= wc /\ k + wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_ikh_blk_ok conn L d size
     ==> wc - rc = 0 \/
         EX (contained (word_add d (word (k + rc)),wc - rc))
            (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `CP:(num#num)list`; `K:(int64#num)list`;
                `L:(int64#num)list`; `d:int64`;
                `size:num`; `k + rc`; `k + wc`] S2N_IKH_ZC_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k + wc) - (k + rc) = wc - rc` SUBST1_TAC THENL
   [ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

let S2N_IKH_ZC_RANGE0 = prove
 (`!conn CP K L (d:int64) size wc.
     wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_ikh_blk_ok conn L d size
     ==> wc = 0 \/
         EX (contained (d,wc)) (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `CP:(num#num)list`; `K:(int64#num)list`;
                `L:(int64#num)list`; `d:int64`;
                `size:num`; `0`; `wc:num`] S2N_IKH_ZC_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    REWRITE_TAC[WORD_ADD_0; SUB_0]]);;

(* the stuffer `in` is a view of buffer_in after the header *)
let S2N_IKH_ZC_IN_RANGE = prove
 (`!conn CP K L (ind:int64) (bd:int64) bsz insz irc iwc.
     irc <= iwc /\ iwc <= insz /\ bsz < 2 EXP 32 /\
     (ind = word 0 ==> insz = 0) /\
     (ind = word 0 \/ ind = word_add bd (word 5) /\ insz + 5 <= bsz) /\
     (bd = word 0 ==> bsz = 0) /\ s2n_ikh_blk_ok conn L bd bsz
     ==> iwc - irc = 0 \/
         EX (contained (word_add ind (word irc),iwc - irc))
            (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN SUBGOAL_THEN `insz = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ASM_REWRITE_TAC[S2N_WORD_ADD_NEST] THEN
    MATCH_MP_TAC S2N_IKH_ZC_RANGE_OFF THEN EXISTS_TAC `bsz:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* a block that is a block of the connection (NULL, empty, or neither the *)
(* connection nor a hole) and a live block: empty or in the zone           *)
let S2N_IKH_ZC_BLOCK = prove
 (`!conn CP K L (d:int64) n.
     ~(conn = word 0) /\ MEM (d,n) L /\ s2n_ikh_blk_ok conn L d n
     ==> n = 0 \/ EX (contained (d,n)) (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_IKH_ZONE_LIVE THEN EXISTS_TAC `(d:int64,n:num)` THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN
  ASM_CASES_TAC `d:int64 = word 0` THENL
   [REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[s2n_ikh_blk_ok]]);;

(* ========================================================================= *)
(* The package of facts about the blocks, and the holes                      *)
(*                                                                           *)
(* s2n_ikh_apart conn HB SEL s: the hole blocks HB are apart from the blocks *)
(* that the other fields of the connection point to (the configuration, the  *)
(* prf space, the hashes, the crypto parameters, the blobs of the stuffers   *)
(* selected by the offsets SEL, the stored ClientHello). s2n_ikh_pkg: those  *)
(* blocks are live and not holes, and the read sets of the regions reached   *)
(* through them (the configuration's, the policy's, the certificates', the   *)
(* key exchange's) are in the zone. S2N_IKH_PKG_OF derives the package from  *)
(* s2n_int_heap.                                                             *)
(* ========================================================================= *)

let ikh_has_const name tm =
  can (find_term (fun t -> try fst(dest_const t) = name
                           with Failure _ -> false)) tm;;

let ikh_head_is name tm =
  (try fst(dest_const(fst(strip_comb tm))) = name with Failure _ -> false);;

let ikh_is_all tm = ikh_head_is "ALL" tm;;

(* the blocks of the owned list that are apart from the holes *)
let s2n_ikh_apart = new_definition
 `s2n_ikh_apart (conn:int64) (HB:(int64#num)list) (SEL:num list)
    (s:armstate) <=>
    ALL (nonoverlapping (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s,
         s2n_config_size)) HB /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__prf_space))) s)
         s2n_prf_working_space_size)) HB /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__hashes))) s)
         s2n_handshake_hashes_size)) HB /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__initial))) s)
         s2n_crypto_parameters_size)) HB /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__secure))) s)
         s2n_crypto_parameters_size)) HB /\
    ALL (\off. MEM off SEL
               ==> bit 0 (read (memory :> bytes8
                     (word_add conn (word (off + 36)))) s)
                   ==> ALL (nonoverlapping
                         (s2n_fp_blk (read (memory :> bytes64
                            (word_add conn (word off))) s)
                            (val(read (memory :> bytes32
                              (word_add conn (word (off + 8)))) s)))) HB)
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out;
         s2n_connection__alert_in] /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s)
         (val(read (memory :> bytes32 (word_add conn
            (word s2n_connection__client_hello__raw_message__size))) s))))
        HB`;;

let s2n_ikh_pkg = new_definition
 `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
    (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
    (cfg:tls_cfg) (ms:(byte list)list) (s:armstate) <=>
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
    ALL (\off. MEM off SEL
               ==> bit 0 (read (memory :> bytes8
                     (word_add conn (word (off + 36)))) s)
                   ==> s2n_ikh_blk_ok conn L
                         (read (memory :> bytes64
                           (word_add conn (word off))) s)
                         (val(read (memory :> bytes32
                           (word_add conn (word (off + 8)))) s)))
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out;
         s2n_connection__alert_in] /\
    s2n_ikh_blk_ok conn L
      (read (memory :> bytes64 (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s)
      (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__client_hello__raw_message__size))) s)) /\
    s2n_ikh_zc conn CP K L (s2n_fp_config conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_cfg_rel cfg conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_cfg_ok conn s) /\
    s2n_ikh_zc conn CP K L (s2n_pol_regions conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_suite conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_kex conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_choice ms conn s)`;;

(* the facts of the package, as a list of theorems; for a concrete list of *)
(* the selected stuffers the membership of the offsets is decided          *)
let S2N_IKH_PKG_FACTS =
  fun th ->
    CONJUNCTS (REWRITE_RULE[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES;
                            AND_CLAUSES]
      (CONV_RULE(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV))
       (REWRITE_RULE[s2n_ikh_pkg; ALL; S2N_WORD_ADD_NEST; MEM] th)));;

(* a block that is apart from every hole is not a hole, if it is non-empty *)
let S2N_IKH_NOT_HOLE = prove
 (`!(x:int64#num) (HB:(int64#num)list).
     ALL (nonoverlapping x) HB /\ ~(SND x = 0) ==> ~(MEM x HB)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ALL] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[S2N_IKH_NONOV_NE]);;

(* a live block that is neither a hole nor empty is in the filtered list *)
let S2N_IKH_MEM_OK = prove
 (`!(live:H->(int64#num)list) (h:H) (HB:(int64#num)list) (c:int64#num).
     MEM c (live h) /\ ALL (nonoverlapping c) HB /\ ~(SND c = 0)
     ==> MEM c (FILTER (\b. ~(MEM b HB)) (live h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MEM_FILTER] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_IKH_NOT_HOLE THEN
  ASM_REWRITE_TAC[]);;

let S2N_IKH_BLK_OK_OF = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (HB:(int64#num)list)
    (d:int64) size.
     (SND (s2n_fp_blk d size) = 0 \/ MEM (s2n_fp_blk d size) (live h)) /\
     nonoverlapping (conn,s2n_connection_size) (s2n_fp_blk d size) /\
     ALL (nonoverlapping (s2n_fp_blk d size)) HB
     ==> s2n_ikh_blk_ok conn (FILTER (\b. ~(MEM b HB)) (live h)) d size`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_blk_ok; s2n_fp_blk; SND] THEN
  ASM_CASES_TAC `d:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `size = 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[MEM_FILTER] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_NOT_HOLE THEN ASM_REWRITE_TAC[SND];
    MP_TAC(SPECL [`(d:int64,size:num)`; `(conn:int64,s2n_connection_size)`]
                 S2N_IKH_NONOV_NE) THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[SND]]);;

let S2N_IKH_PTR_OK = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (HB:(int64#num)list)
    (p:int64) sz.
     (SND (s2n_fp_blk p sz) = 0 \/ MEM (s2n_fp_blk p sz) (live h)) /\
     nonoverlapping (conn,s2n_connection_size) (s2n_fp_blk p sz) /\
     ALL (nonoverlapping (s2n_fp_blk p sz)) HB /\ ~(sz = 0)
     ==> p = word 0 \/ MEM (p,sz) (FILTER (\b. ~(MEM b HB)) (live h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `HB:(int64#num)list`; `p:int64`; `sz:num`]
               S2N_IKH_BLK_OK_OF) THEN
  ASM_REWRITE_TAC[s2n_ikh_blk_ok] THEN MESON_TAC[]);;

let S2N_IKH_HEAP_FACTS_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    if ikh_head_is "s2n_int_heap" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th))
    else NO_TAC);;

let S2N_IKH_ZC_FOREIGN = prove
 (`!pc conn CP K (live:H->(int64#num)list) (h:H) cfg ms
    (HB:(int64#num)list) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     MEM (word 0:int64,4096) K /\ MEM (word pc:int64,846976) K /\
     MEM (word(pc + 1016080):int64,205832) K /\
     ALL (\hb. MEM hb (s2n_owned conn s)) HB
     ==> s2n_ikh_zc conn CP K (FILTER (\b. ~(MEM b HB)) (live h))
           (s2n_fp_foreign cfg conn ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_ikh_zc] THEN
  S2N_IKH_HEAP_FACTS_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_is_all (concl th) && ikh_has_const "s2n_fp_foreign" (concl th)
    then MP_TAC th else NO_TAC) THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN
  STRIP_TAC THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EX]) THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_IKH_ZONE_KNOWN THEN
    FIRST (map (fun b -> (EXISTS_TAC b THEN ASM_REWRITE_TAC[]) THEN NO_TAC)
      [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
       `(word(pc + 1016080):int64,205832)`]);
    ASM_CASES_TAC `SND (r:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM] o
      check (fun th -> match concl th with
          Comb(Comb(Const("EX",_),_),_) -> true | _ -> false)) THEN
    FIRST_X_ASSUM(fun th ->
      if ikh_is_all (concl th) && ikh_has_const "s2n_owned" (concl th) &&
         ikh_has_const "nonoverlapping" (concl th) &&
         not (ikh_has_const "SND" (concl th)) &&
         not (ikh_has_const "MEM" (concl th))
      then ASSUME_TAC(REWRITE_RULE[GSYM ALL_MEM] th) else NO_TAC) THEN
    MATCH_MP_TAC S2N_IKH_ZONE_LIVE THEN EXISTS_TAC `b:int64#num` THEN
    ASM_REWRITE_TAC[MEM_FILTER] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `MEM (b:int64#num) (s2n_owned (conn:int64) (s:armstate))`
        ASSUME_TAC THENL
       [UNDISCH_TAC `ALL (\hb. MEM hb (s2n_owned (conn:int64) (s:armstate)))
                       (HB:(int64#num)list)` THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[S2N_IKH_CONTAINED_NONOV]];
      DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `MEM (conn:int64,s2n_connection_size)
                      (s2n_owned (conn:int64) (s:armstate))` ASSUME_TAC THENL
       [REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; MEM];
        ASM_MESON_TAC[S2N_IKH_CONTAINED_NONOV]]]]);;

let S2N_IKH_PKG_TAC : tactic =
  FIRST [(* the configuration *)
         MATCH_MP_TAC S2N_IKH_MEM_OK THEN ASM_REWRITE_TAC[SND] THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         (* the pointers to the blocks that the connection owns *)
         MATCH_MP_TAC S2N_IKH_PTR_OK THEN EXISTS_TAC `conn:int64` THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         (* the blobs of the stuffers *)
         DISCH_THEN(fun mem -> DISCH_THEN(fun bit0 ->
           ASSUME_TAC mem THEN ASSUME_TAC bit0 THEN
           RULE_ASSUM_TAC(REWRITE_RULE[mem; bit0]))) THEN
         MATCH_MP_TAC S2N_IKH_BLK_OK_OF THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         (* the stored ClientHello *)
         MATCH_MP_TAC S2N_IKH_BLK_OK_OF THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC];;

let S2N_IKH_PKG_OF = prove
 (`!pc ka kl cfg ms (conn:int64) CP K (live:H->(int64#num)list) (h:H)
    (HB:(int64#num)list) (SEL:num list) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     MEM (word 0:int64,4096) K /\ MEM (word pc:int64,846976) K /\
     MEM (word(pc + 1016080):int64,205832) K /\
     ALL (\hb. MEM hb (s2n_owned conn s)) HB /\
     s2n_ikh_apart conn HB SEL s
     ==> s2n_ikh_pkg conn CP K (FILTER (\b. ~(MEM b HB)) (live h)) SEL
           pc ka kl cfg ms s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(SPEC `CP:(num#num)list` (MATCH_MP S2N_IKH_ZC_FOREIGN
      (CONJ (CONJUNCT1 th) (CONJ (el 1 (CONJUNCTS th))
        (CONJ (el 2 (CONJUNCTS th)) (CONJ (el 3 (CONJUNCTS th))
          (el 4 (CONJUNCTS th)))))))) THEN
    STRIP_ASSUME_TAC th) THEN
  S2N_IKH_HEAP_FACTS_TAC THEN
  (* the pairwise facts: the connection is apart from the other blocks *)
  FIRST_X_ASSUM(fun th ->
    if ikh_head_is "PAIRWISE" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_IKH_PW12
           (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_is_all (concl th) && ikh_has_const "s2n_owned" (concl th) &&
       ikh_has_const "MEM" (concl th) && ikh_has_const "SND" (concl th) &&
       not (ikh_has_const "nonoverlapping" (concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF;
                                           LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_head_is "s2n_ikh_apart" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_ikh_apart; ALL; S2N_WORD_ADD_NEST] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_head_is "s2n_ikh_zc" (concl th) &&
       ikh_has_const "s2n_fp_foreign" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_fp_foreign;
                                          S2N_IKH_ZC_APPEND] th))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  REWRITE_TAC[s2n_ikh_pkg; ALL; S2N_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN S2N_IKH_PKG_TAC);;

(* ========================================================================= *)
(* Generic classification lemmas used by the templates                       *)
(* ========================================================================= *)

(* the fields of the default certificates *)
let S2N_IKH_ZC_CFGOK_CERTS = prove
 (`!conn CP K L cfg pkv ka kl (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s /\
     s2n_ikh_zc conn CP K L (s2n_fp_cfg_rel cfg conn s)
     ==> s2n_ikh_zc conn CP K L (s2n_fpl_cfgok_certs conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_cfgok_certs; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
    `\p:num#int64. s2n_cfgok_cert_fields p (s:armstate)`
    S2N_IKH_ZC_ITLIST)) THEN
  X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
               S2N_CFG_REL_CERT_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_cfgok_cert_fields; LET_DEF; LET_END_DEF; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_IKH_ZC_MEM2 THEN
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

(* a pointer to a curve of the policy, or NULL: the region of its code *)
let S2N_IKH_ZC_CURVE_PTR = prove
 (`!conn CP K L SEL pc ka kl cfg ms0 (s:armstate) (p:int64) (j:num).
     s2n_ikh_pkg conn CP K L SEL pc ka kl cfg ms0 s /\
     MEM (word 0:int64,4096) K /\
     (p = word 0 \/
      j < LENGTH (s2n_pol_curve_list conn s) /\
      p = EL j (s2n_pol_curve_list conn s))
     ==> 2 = 0 \/ EX (contained (p,2)) (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN STRIP_ASSUME_TAC))) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC S2N_IKH_ZC_NULL_REGION THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC S2N_IKH_ZC_NULL_REGION THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_IKH_PKG_FACTS o
        check (fun th -> ikh_head_is "s2n_ikh_pkg" (concl th))) THEN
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
      MATCH_MP_TAC S2N_IKH_ZC_MEM2 THEN
      EXISTS_TAC `s2n_pol_regions (conn:int64) (s:armstate)` THEN
      EXISTS_TAC `p:int64` THEN EXISTS_TAC `8` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL [`p:int64`; `0`; `2`; `8`] S2N_NEGW_CONTAINED_OFF) THEN
        REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC]]]]);;

(* the stored ClientHello: a live block of the allocator, not a hole, that  *)
(* is a block of the connection (NULL, empty, or neither the connection nor *)
(* a hole): empty or in the zone                                            *)
let S2N_IKH_ZC_BLOCK2 = prove
 (`!conn CP K (live:H->(int64#num)list) (h:H) (HB:(int64#num)list)
    (d:int64) n.
     ~(conn = word 0) /\ MEM (d,n) (live h) /\
     ALL (\hb. ~(FST hb = word 0)) HB /\
     s2n_ikh_blk_ok conn (FILTER (\b. ~(MEM b HB)) (live h)) d n
     ==> n = 0 \/
         EX (contained (d,n))
            (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_IKH_ZONE_LIVE THEN EXISTS_TAC `(d:int64,n:num)` THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN
  ASM_CASES_TAC `d:int64 = word 0` THENL
   [ASM_REWRITE_TAC[MEM_FILTER; PAIR_EQ] THEN
    UNDISCH_TAC `ALL (\hb. ~(FST hb = word 0)) (HB:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(word 0:int64,n:num)`) THEN
    REWRITE_TAC[FST] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `s2n_ikh_blk_ok conn (FILTER (\b. ~(MEM b HB))
                   ((live:H->(int64#num)list) (h:H))) d n` THEN
    ASM_REWRITE_TAC[s2n_ikh_blk_ok] THEN MESON_TAC[]]);;

(* ========================================================================= *)
(* The window is apart from the zone                                         *)
(* ========================================================================= *)

(* a region apart from the pieces of the connection, the known regions     *)
(* and the live blocks of L other than the connection is apart from the    *)
(* zone *)
let S2N_IKH_ZONE_APART = prove
 (`!conn CP K L (w:int64#num).
     ALL (nonoverlapping w) (s2n_ikh_pieces conn CP) /\
     ALL (nonoverlapping w) K /\
     ALL (nonoverlapping w)
         (FILTER (\b. ~(b = (conn,s2n_connection_size))) L)
     ==> ALL (nonoverlapping w) (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_zone; ALL_APPEND] THEN
  CONV_TAC TAUT);;

(* a region apart from the connection is apart from its pieces *)
let S2N_IKH_PIECES_APART_CONN = prove
 (`!conn CP (w:int64#num).
     nonoverlapping w (conn,s2n_connection_size) /\
     ALL (\p. FST p + SND p <= s2n_connection_size) CP
     ==> ALL (nonoverlapping w) (s2n_ikh_pieces conn CP)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_ikh_pieces; MAP; ALL] THEN REPEAT STRIP_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPEC `w:int64#num`) THEN
    ASM_REWRITE_TAC[s2n_ikh_pieces]]);;

(* a field of the connection that is apart from the pieces *)
let S2N_IKH_PIECES_APART_FIELD = prove
 (`!conn CP wk wn.
     ALL (\p. (wk + wn <= FST p \/ FST p + SND p <= wk) /\
              FST p + SND p <= s2n_connection_size) CP /\
     wk + wn <= s2n_connection_size
     ==> ALL (nonoverlapping (word_add conn (word wk),wn))
             (s2n_ikh_pieces conn CP)`,
  REWRITE_TAC[s2n_ikh_pieces] THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "HD")
    (LABEL_TAC "TL")) (LABEL_TAC "BD")) THEN
  CONJ_TAC THENL
   [USE_THEN "HD" STRIP_ASSUME_TAC THEN
    MATCH_MP_TAC S2N_NONOV_OFFSETS THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* a region of the connection is apart from the other live blocks *)
let S2N_IKH_FILTER_CONN_APART = prove
 (`!(live:H->(int64#num)list) (h:H) (HB:(int64#num)list) (conn:int64)
    (w:int64#num).
     PAIRWISE nonoverlapping (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     contained w (conn,s2n_connection_size)
     ==> ALL (nonoverlapping w)
           (FILTER (\b. ~(b = (conn,s2n_connection_size)))
              (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN X_GEN_TAC `b:int64#num` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
  EXISTS_TAC `(live:H->(int64#num)list) h` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* a region in a hole block is apart from the other live blocks *)
let S2N_IKH_FILTER_HOLE_APART = prove
 (`!(live:H->(int64#num)list) (h:H) (HB:(int64#num)list) (conn:int64)
    (hb:int64#num) (w:int64#num).
     PAIRWISE nonoverlapping (live h) /\ MEM hb (live h) /\ MEM hb HB /\
     contained w hb
     ==> ALL (nonoverlapping w)
           (FILTER (\b. ~(b = (conn,s2n_connection_size)))
              (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN X_GEN_TAC `b:int64#num` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `hb:int64#num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
  EXISTS_TAC `(live:H->(int64#num)list) h` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* a region of a block that is apart from every known region is apart from *)
(* them *)
let S2N_IKH_ALL_APART_SUB = prove
 (`!(K:(int64#num)list) (z:int64#num) (w:int64#num).
     ALL (\x. nonoverlapping x z) K /\ contained w z
     ==> ALL (nonoverlapping w) K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC S2N_ALL_NONOV_R THEN
  EXISTS_TAC `z:int64#num` THEN ASM_REWRITE_TAC[]);;

(* the stack window and the other regions of the environment: a region    *)
(* that is apart from the zone of the wrapper and from the connection is   *)
(* apart from this zone                                                     *)
let S2N_IKH_ZF_OLD1 = prove
 (`!pc ka kl io iol (conn:int64) CP K (live:H->(int64#num)list) (h:H)
    (HB:(int64#num)list) (w:int64#num).
     ALL (nonoverlapping w) (s2n_negw_zone pc ka kl io iol conn live h) /\
     nonoverlapping w (conn,s2n_connection_size) /\
     ALL (\p. FST p + SND p <= s2n_connection_size) CP /\
     ALL (\b. MEM b (s2n_negw_known pc ka kl io iol)) K
     ==> ALL (nonoverlapping w)
           (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_negw_zone; ALL_APPEND] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_APART THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_PIECES_APART_CONN THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (\b. MEM b (s2n_negw_known pc ka kl io iol))
                   (K:(int64#num)list)` THEN
    UNDISCH_TAC `ALL (nonoverlapping (w:int64#num))
                   (s2n_negw_known pc ka kl io iol)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    UNDISCH_TAC `ALL (nonoverlapping (w:int64#num))
       (FILTER (\b. ~(b = (conn:int64,s2n_connection_size)))
          ((live:H->(int64#num)list) (h:H)))` THEN
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]]);;

let S2N_IKH_ZF_OLD = prove
 (`!pc ka kl io iol (conn:int64) CP K (live:H->(int64#num)list) (h:H)
    (HB:(int64#num)list) (WW:(int64#num)list).
     s2n_zf pc ka kl io iol conn live h WW /\
     ALL (\w. nonoverlapping w (conn,s2n_connection_size)) WW /\
     ALL (\p. FST p + SND p <= s2n_connection_size) CP /\
     ALL (\b. MEM b (s2n_negw_known pc ka kl io iol)) K
     ==> s2n_ikh_zf conn CP K (FILTER (\b. ~(MEM b HB)) (live h)) WW`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_zf] THEN STRIP_TAC THEN
  MATCH_MP_TAC ALL_MONO_LIST THEN
  EXISTS_TAC `\w:int64#num.
    ALL (nonoverlapping w) (s2n_negw_zone pc ka kl io iol conn
                              (live:H->(int64#num)list) (h:H)) /\
    nonoverlapping w (conn:int64,s2n_connection_size)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:int64#num` THEN BETA_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_IKH_ZF_OLD1 THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
                          `iol:num`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL_CONJ_LIST] THEN CONJ_TAC THENL
     [UNDISCH_TAC `s2n_zf pc ka kl io iol (conn:int64)
                    (live:H->(int64#num)list) (h:H) (WW:(int64#num)list)` THEN
      REWRITE_TAC[s2n_zf];
      FIRST_ASSUM ACCEPT_TAC]]);;

(* a field of the connection that is apart from the pieces of the zone *)
let S2N_IKH_ZF_FIELD = prove
 (`!conn CP K (live:H->(int64#num)list) (h:H) (HB:(int64#num)list) wk wn.
     ALL (\p. (wk + wn <= FST p \/ FST p + SND p <= wk) /\
              FST p + SND p <= s2n_connection_size) CP /\
     wk + wn <= s2n_connection_size /\
     PAIRWISE nonoverlapping (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     ALL (\x. nonoverlapping x (conn,s2n_connection_size)) K
     ==> ALL (nonoverlapping (word_add conn (word wk),wn))
           (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word wk),wn)
                         (conn,s2n_connection_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_IKH_ZONE_APART THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_PIECES_APART_FIELD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_ALL_NONOV_R THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IKH_FILTER_CONN_APART THEN ASM_REWRITE_TAC[]]);;

(* a region inside a hole block *)
let S2N_IKH_ZF_HOLE = prove
 (`!conn CP K (live:H->(int64#num)list) (h:H) (HB:(int64#num)list)
    (hb:int64#num) (w:int64#num).
     PAIRWISE nonoverlapping (live h) /\ MEM hb (live h) /\ MEM hb HB /\
     contained w hb /\ ~(hb = (conn,s2n_connection_size)) /\
     MEM (conn,s2n_connection_size) (live h) /\
     ALL (\x. nonoverlapping x hb) K /\
     ALL (\p. FST p + SND p <= s2n_connection_size) CP
     ==> ALL (nonoverlapping w)
           (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_IKH_ZONE_APART THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_PIECES_APART_CONN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `hb:int64#num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC S2N_IKH_ALL_APART_SUB THEN EXISTS_TAC `hb:int64#num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IKH_FILTER_HOLE_APART THEN
    MAP_EVERY EXISTS_TAC [`hb:int64#num`] THEN ASM_REWRITE_TAC[]]);;

(* a region inside a known region that is not in K *)
let S2N_IKH_ZF_KNOWN = prove
 (`!conn CP K (live:H->(int64#num)list) (h:H) (HB:(int64#num)list)
    (k0:int64#num) (w:int64#num).
     ALL (\x. nonoverlapping x k0) K /\
     nonoverlapping k0 (conn,s2n_connection_size) /\
     ALL (nonoverlapping k0) (live h) /\ contained w k0 /\
     ALL (\p. FST p + SND p <= s2n_connection_size) CP
     ==> ALL (nonoverlapping w)
           (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_IKH_ZONE_APART THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_PIECES_APART_CONN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `k0:int64#num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IKH_ALL_APART_SUB THEN EXISTS_TAC `k0:int64#num` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (nonoverlapping (k0:int64#num))
                   ((live:H->(int64#num)list) (h:H))` THEN
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `k0:int64#num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
