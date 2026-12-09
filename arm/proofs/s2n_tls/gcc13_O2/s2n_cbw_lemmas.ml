(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas about stack windows whose size is symbolic, for the proofs of the  *)
(* receive chain at the callback window cbw (s2n_connection_recv_stuffer_    *)
(* fair_cbw_proof.ml and the files that follow it). The stack region of a    *)
(* function that calls the receive callback is its frame of fr bytes with    *)
(* the window cbw of the callback below it, (word_sub sp (word(fr + cbw)),   *)
(* fr + cbw) for the stack pointer sp at its entry; the callback is called   *)
(* with the stack pointer sp1 = word_sub sp (word fr) and its window is the  *)
(* bottom part (word_sub sp1 (word cbw),cbw) of the region, which is not     *)
(* of the form of the windows of s2n_skmono_proof.ml (the top parts of the   *)
(* region, with the same top sp). NONOVERLAPPING_TAC cannot compare regions  *)
(* of symbolic size, so the facts about the pieces are derived from the ones *)
(* about the whole by the lemmas below, and the proofs keep the pieces as    *)
(* separate regions.                                                         *)
(*                                                                           *)
(* The lemmas of s2n_skmono_proof.ml (S2N_SKM_CONTAINED, S2N_SKM_NONOV,      *)
(* S2N_SKM_NONOV_RIGHT, S2N_SKM_ALL) give the top parts.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The base of the callee window, as the base of the region.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CBW_WORD_SUB_SUB = prove
 (`!(sp:int64) a c.
     word_sub (word_sub sp (word a)) (word c) = word_sub sp (word(a + c))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The bottom part of a region: k + n bytes from b contain the n bytes.      *)
(* ------------------------------------------------------------------------- *)

let S2N_CBW_CONTAINED_PREFIX = prove
 (`!(b:int64) n k. contained (b,n) (b,k + n)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARITH_TAC);;

let S2N_CBW_NONOV_PREFIX = prove
 (`!(b:int64) n k (c:int64) l.
     nonoverlapping (b,k + n) (c,l) ==> nonoverlapping (b,n) (c,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `k + n:num`; `c:int64`; `l:num`] THEN
  ASM_REWRITE_TAC[S2N_CBW_CONTAINED_PREFIX; CONTAINED_REFL]);;

let S2N_CBW_NONOV_PREFIX_RIGHT = prove
 (`!(b:int64) n k (c:int64) l.
     nonoverlapping (c,l) (b,k + n) ==> nonoverlapping (c,l) (b,n)`,
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  REWRITE_TAC[S2N_CBW_NONOV_PREFIX]);;

(* ------------------------------------------------------------------------- *)
(* The window of the callee below the frame, in the region of the caller.    *)
(* ------------------------------------------------------------------------- *)

let S2N_CBW_CONTAINED_CALLEE = prove
 (`!(sp:int64) fr cbw.
     contained (word_sub (word_sub sp (word fr)) (word cbw),cbw)
               (word_sub sp (word(fr + cbw)),fr + cbw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CBW_WORD_SUB_SUB] THEN
  MATCH_ACCEPT_TAC S2N_CBW_CONTAINED_PREFIX);;

let S2N_CBW_NONOV_CALLEE = prove
 (`!(sp:int64) fr cbw (c:int64) l.
     nonoverlapping (word_sub sp (word(fr + cbw)),fr + cbw) (c,l)
     ==> nonoverlapping (word_sub (word_sub sp (word fr)) (word cbw),cbw)
                        (c,l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CBW_WORD_SUB_SUB] THEN
  MATCH_ACCEPT_TAC S2N_CBW_NONOV_PREFIX);;

let S2N_CBW_NONOV_CALLEE_RIGHT = prove
 (`!(sp:int64) fr cbw (c:int64) l.
     nonoverlapping (c,l) (word_sub sp (word(fr + cbw)),fr + cbw)
     ==> nonoverlapping (c,l)
                        (word_sub (word_sub sp (word fr)) (word cbw),cbw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CBW_WORD_SUB_SUB] THEN
  MATCH_ACCEPT_TAC S2N_CBW_NONOV_PREFIX_RIGHT);;

(* ------------------------------------------------------------------------- *)
(* The frame of the caller (fr bytes at sp1 = sp - fr) and the window of the *)
(* callee below it do not overlap, when the region apart from some nonempty  *)
(* region of the environment has no wrap-around.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CBW_NONOV_FRAME = prove
 (`!(sp:int64) fr cbw (c:int64) l.
     nonoverlapping (word_sub sp (word(fr + cbw)),fr + cbw) (c,l) /\
     ~(l = 0)
     ==> nonoverlapping (word_sub (word_sub sp (word fr)) (word cbw),cbw)
                        (word_sub sp (word fr),fr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word_sub (word_sub (sp:int64) (word fr))
                                (word cbw),cbw + fr) (c,l)` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_CBW_WORD_SUB_SUB] THEN
    SUBGOAL_THEN `cbw + fr = fr + cbw` SUBST1_TAC THENL
     [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`word_sub (sp:int64) (word fr)`; `cbw:num`; `fr:num`;
                `c:int64`; `l:num`]
               (CONJUNCT2(CONJUNCT2 ALLOC_STACK_SPLIT))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]));;
