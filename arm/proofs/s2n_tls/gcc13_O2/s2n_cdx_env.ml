(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Helpers of the proofs of the lemmas of the receive callbacks for the      *)
(* narrow contract with a second region, s2n_cdx_recv_contract_gcc13_O2 of   *)
(* s2n_cdx_lift_spec.ml: lemmas and tactics, no statements.                  *)
(*                                                                           *)
(* A structure that a callback reads is in the image, in the data segment of *)
(* the library or in the second region (s2n_cdx_env_gcc13_O2): its apartness *)
(* from the stack window, the thread-local block, the stuffer and the        *)
(* connection follows from those of the three regions, which the contract    *)
(* gives. The structures that lie in the data segment by the layout (the     *)
(* GOT slots, the data of the library) are shown to be in the environment by *)
(* arithmetic on the numerals of the layout. The tactics are those of the    *)
(* proofs of s2n_contracts_discharged_5.ml (S2N_CD5_ENV_FACTS_TAC) with the  *)
(* environment (ea,el) replaced by the three regions.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* A region in the environment is apart from what the three regions are      *)
(* apart from.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CDX_ENV_APART = prove
 (`!pc xa xl (a:int64) m (b:int64) n.
     s2n_cdx_env_gcc13_O2 pc xa xl (a,m) /\
     nonoverlapping (b,n) (word pc:int64,libs2n_size) /\
     nonoverlapping (b,n) (word(pc + libs2n_data):int64,libs2n_data_size) /\
     nonoverlapping (b,n) (xa:int64,xl)
     ==> nonoverlapping (a,m) (b,n) /\ nonoverlapping (b,n) (a,m)`,
  let case rb rl =
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`; rb; rl] THEN
      ASM_REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0;
                      ADD_CLAUSES; LE_REFL];
      MESON_TAC[NONOVERLAPPING_SYM]] in
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cdx_env_gcc13_O2] THEN STRIP_TAC THENL
   [case `word pc:int64` `libs2n_size:num`;
    case `word(pc + libs2n_data):int64` `libs2n_data_size:num`;
    case `xa:int64` `xl:num`]);;

(* A region (word(pc + k),m) of the data segment, by the numerals of the     *)
(* layout, and the tactic that proves it.                                    *)

let S2N_CDX_CONTAINED_NUM_TAC =
  REWRITE_TAC[CONTAINED_QFREE; WORD_ADD;
              WORD_RULE `word_sub (word_add a x) (word_add a y):int64 =
                         word_sub x y`] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The facts of a region rgn in the environment (s2n_cdx_env_gcc13_O2 pc xa  *)
(* xl rgn among the assumptions): its apartness from the stack window of 512 *)
(* bytes, the thread-local block and the stuffer, and from the connection.   *)
(* The names pc, xa, xl, stackpointer, tlsb, stuffer and conn are those of   *)
(* the proofs.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CDX_ENV_TAC rgn =
  let ra,rm = dest_pair rgn in
  SUBGOAL_THEN
   (subst [rgn,`r:int64#num`]
     `!a:int64 m. nonoverlapping (a,m) (word pc:int64,libs2n_size) /\
                  nonoverlapping (a,m)
                   (word(pc + libs2n_data):int64,libs2n_data_size) /\
                  nonoverlapping (a,m) (xa:int64,xl:num)
                  ==> nonoverlapping (a,m) (r:int64#num)`)
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`pc:num`; `xa:int64`; `xl:num`; ra; rm; `a:int64`;
                  `m:num`] S2N_CDX_ENV_APART) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC];;

let S2N_CDX_ENV_FACTS_TAC rgn =
  S2N_CDX_ENV_TAC rgn THEN
  SUBGOAL_THEN
   (subst [rgn,`r:int64#num`]
     `nonoverlapping (word_sub stackpointer (word 512),512) (r:int64#num) /\
      nonoverlapping (tlsb:int64,libs2n_tls_size) r /\
      nonoverlapping (stuffer:int64,40) r`)
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRY(SUBGOAL_THEN
       (subst [rgn,`r:int64#num`]
         `nonoverlapping (conn:int64,s2n_connection_size) (r:int64#num)`)
       ASSUME_TAC THENL
        [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         ALL_TAC]);;

(* The same for a region that lies in the data segment of the library by     *)
(* the layout: the environment fact is shown first.                          *)

let S2N_CDX_DATA_FACTS_TAC rgn =
  SUBGOAL_THEN
   (subst [rgn,`r:int64#num`] `s2n_cdx_env_gcc13_O2 pc xa xl (r:int64#num)`)
   ASSUME_TAC THENL
   [REWRITE_TAC[s2n_cdx_env_gcc13_O2] THEN DISJ2_TAC THEN DISJ1_TAC THEN
    S2N_CDX_CONTAINED_NUM_TAC;
    ALL_TAC] THEN
  S2N_CDX_ENV_FACTS_TAC rgn;;

(* ------------------------------------------------------------------------- *)
(* The facts at s0: the statement of a lemma says what the callback reads as *)
(* facts about the states with the image loaded and the contents dv and xv   *)
(* of the data segment and of the second region; the state s0 is one.        *)
(* ------------------------------------------------------------------------- *)

let S2N_CDX_STATE_TAC lab =
  REMOVE_THEN lab (MP_TAC o SPEC `s0:armstate`) THEN
  REWRITE_TAC[s2n_cdx_state_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC;;
