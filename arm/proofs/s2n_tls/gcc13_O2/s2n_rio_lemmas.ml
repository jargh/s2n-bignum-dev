(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas of the proof of s2n_handshake_read_io about ensures: sequencing at *)
(* a label, with a postcondition that is already the final one on one        *)
(* disjunct (the escape), the cases of a precondition, and an existential    *)
(* in the precondition.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_defs.ml";;

let S2N_RIO_SEQ_PTH = prove
 (`forall program_decodes pcounter pc' Q.
        C ,, C = C /\
        ensures step (\s. program_decodes s /\
                          read pcounter s = word pc'' /\
                          P s)
                     (\s. program_decodes s /\
                          read pcounter s = word pc' /\
                          Q s)
                     C /\
        ensures step (\s. program_decodes s /\
                          read pcounter s = word pc' /\
                          Q s)
                     R C
        ==> ensures step (\s. program_decodes s /\
                              read pcounter s = word pc'' /\
                              P s)
                          R C`,
    REWRITE_TAC[ENSURES_TRANS_SIMPLE]);;

let S2N_RIO_ENSURES_OR = prove
 (`!(step:A->A->bool) P1 P2 Q C.
     ensures step P1 Q C /\ ensures step P2 Q C
     ==> ensures step (\s. P1 s \/ P2 s) Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_RIO_SEQ_DISJ = prove
 (`!(step:A->A->bool) (P:A->bool) A B R C.
     C ,, C = C /\ (=) subsumed C /\
     ensures step P (\s. A s \/ B s) C /\
     ensures step B R C /\ (!s. A s ==> R s)
     ==> ensures step P R C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
  EXISTS_TAC `\s:A. A s \/ B s` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RIO_ENSURES_OR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_ALREADY THEN ASM_REWRITE_TAC[]);;

let S2N_RIO_ENSURES_EXISTS = prove
 (`!(step:A->A->bool) (P:B->A->bool) Q C.
     (!x. ensures step (P x) Q C)
     ==> ensures step (\s. ?x. P x s) Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN MESON_TAC[]);;

(* the cases of a precondition *)

let S2N_RIO_ENSURES_CASES = prove
 (`!(step:A->A->bool) (P:A->bool) (c:A->bool) Q C.
     ensures step (\s. P s /\ c s) Q C /\
     ensures step (\s. P s /\ ~c s) Q C
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN MESON_TAC[]);;
