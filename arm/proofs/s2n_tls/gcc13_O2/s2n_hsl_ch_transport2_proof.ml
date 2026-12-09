(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TRANSPORT OF THE KEY EXCHANGE BYTE OF THE SUITES: the proof of        *)
(* s2n_hsl_ch_transport2_spec.ml, with the lemmas and the tactics of         *)
(* s2n_hsl_ch_transport_proof.ml.                                            *)
(*                                                                           *)
(* The pointer kx_i of the key exchange object of the suite i is, as a       *)
(* number, the field at the offset 32 of the bytes csv i of the suite        *)
(* (S2N_HCT_KXFIELD with the lemmas of the reads of bytes of components), so *)
(* the pointer that the entry state has in the suite; the suite is a member  *)
(* of the list of suites of the policy (S2N_HCT_SUITE_LIST_GHOST), the       *)
(* region of one byte at kx_i is a member of s2n_pol_regions                 *)
(* (S2N_HCT_POL_SUITE_KX), and a member of that list that is not empty is in *)
(* the image or in its data when the policy is static                        *)
(* (S2N_HCT_STATIC_REGION); S2N_HCT_STATIC_KEPT then gives the byte at the   *)
(* exit state.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_transport2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_transport_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The pointer of the key exchange object from the bytes of the suite.       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_KXFIELD = prove
 (`!(a:int64) (s:armstate) (v:num).
     read (memory :> bytes (a,104)) s = v
     ==> s2n_sca_kex_gcc13_O2 v =
         read (memory :> bytes64 (word_add a (word 32))) s`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[s2n_sca_kex_gcc13_O2; s2n_sca_field_gcc13_O2; S2N_RD64;
              READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCT_EFFV0 = prove
 (`!(csv:num->num) (svv:num->num) i.
     s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv i = csv i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sca_effv_gcc13_O2] THEN
  SUBGOAL_THEN `~((word 0:byte) = word 30)` (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The suite is in the list of the policy; the region of its key exchange    *)
(* is in the regions of the policy; a region of the policy is in the image   *)
(* or its data.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_SUITE_LIST_GHOST = prove
 (`!(conn:int64) (s:armstate) (config:int64) (override:int64)
    (cpolicy:int64) (pol:int64) (cp:int64) (ncs:int16) (suites:int64) i.
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     read (memory :> bytes64 (word_add conn (word 16))) s = override /\
     read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
     pol = (if override = word 0 then cpolicy else override) /\
     read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
     read (memory :> bytes16 cp) s = ncs /\
     read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
     i < val ncs
     ==> MEM (read (memory :> bytes64 (word_add suites (word (8 * i)))) s)
             (s2n_pol_suite_list conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_policy_of conn (s:armstate) = pol` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCT_POLICY_OF THEN
    MAP_EVERY EXISTS_TAC [`config:int64`; `override:int64`;
                          `cpolicy:int64`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  s2n_hct_drop_pol THEN
  SUBGOAL_THEN `s2n_pol_cp conn (s:armstate) = cp` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_cp] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`conn:int64`; `s:armstate`; `i:num`]
                S2N_HCT_SUITE_LIST_MEM) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCT_POL_SUITE_KX = prove
 (`!(conn:int64) (s:armstate) (cs:int64).
     MEM cs (s2n_pol_suite_list conn s)
     ==> MEM (s2n_fp_blk (read (memory :> bytes64
                (word_add cs (word s2n_cipher_suite__key_exchange_alg))) s) 1)
             (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  MP_TAC(ISPECL [`\cs. s2n_pol_suite_regions cs (s:armstate)`;
                 `s2n_pol_suite_list conn (s:armstate)`; `cs:int64`;
                 `s2n_fp_blk (read (memory :> bytes64
                    (word_add (cs:int64)
                       (word s2n_cipher_suite__key_exchange_alg)))
                    (s:armstate)) 1`] S2N_HCT_ITLIST_MEM) THEN
  ASM_REWRITE_TAC[s2n_pol_suite_regions; LET_DEF; LET_END_DEF; MEM]);;

let S2N_HCT_STATIC_REGION = prove
 (`!pc (conn:int64) (s:armstate) (r:int64#num).
     s2n_pol_static pc conn s /\ MEM r (s2n_pol_regions conn s) /\
     ~(SND r = 0)
     ==> EX (contained r) [word 0,4096; word pc,libs2n_size;
                           word(pc + libs2n_data),libs2n_data_size]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pol_static; GSYM ALL_MEM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:int64#num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "s2n_pol_regions"))
        (concl th))) THEN
  ASM_REWRITE_TAC[EX] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transport.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_KX_G = prove(S2N_HCT_KX_G_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64
      (word_add suites (word (8 * i)))) (s0:armstate) = (cs:num->int64) i`
    ASSUME_TAC THENL [S2N_HCT_ETA_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes ((cs:num->int64) i,104))
      (s0:armstate) = (csv:num->num) i` ASSUME_TAC THENL
   [S2N_HCT_ETA_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes8 (s2n_sca_kex_gcc13_O2
      (s2n_sca_effv_gcc13_O2 (word 0:byte) csv csv i))) (s0:armstate) =
      (eph:num->byte) i` ASSUME_TAC THENL [S2N_HCT_ETA_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_sca_kex_gcc13_O2
      (s2n_sca_effv_gcc13_O2 (word 0:byte) csv csv i) =
      read (memory :> bytes64 (word_add ((cs:num->int64) i) (word 32)))
           (s0:armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HCT_EFFV0] THEN MATCH_MP_TAC S2N_HCT_KXFIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM ((cs:num->int64) i)
                    (s2n_pol_suite_list conn (s0:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `config:int64`;
                  `override:int64`; `cpolicy:int64`; `pol:int64`; `cp:int64`;
                  `ncs:int16`; `suites:int64`; `i:num`]
                 S2N_HCT_SUITE_LIST_GHOST) THEN
    ANTS_TAC THENL [S2N_HCT_ANTS_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`conn:int64`; `s0:armstate`; `(cs:num->int64) i`]
                S2N_HCT_POL_SUITE_KX) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(read (memory :> bytes64
      (word_add ((cs:num->int64) i) (word 32))) (s0:armstate) = word 0)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `~(s2n_sca_kex_gcc13_O2
      (s2n_sca_effv_gcc13_O2 (word 0:byte) csv csv i) = word 0)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`pc:num`; `conn:int64`; `s0:armstate`;
                 `s2n_fp_blk (read (memory :> bytes64
                    (word_add ((cs:num->int64) i) (word 32))) (s0:armstate))
                     1`] S2N_HCT_STATIC_REGION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_fp_blk; SND] THEN ASM_REWRITE_TAC[ARITH_EQ]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `s2n_fp_blk (read (memory :> bytes64
      (word_add ((cs:num->int64) i) (word 32))) (s0:armstate)) 1 =
      (read (memory :> bytes64 (word_add (cs i) (word 32))) s0,1)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[s2n_fp_blk]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_comb(concl th) &&
                  s2n_hct_has_const "EX" (concl th) then MP_TAC th
                  else failwith "x") THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes8 (read (memory :> bytes64
      (word_add ((cs:num->int64) i) (word 32))) (s0:armstate))) s0 =
      (eph:num->byte) i` ASSUME_TAC THENL
   [UNDISCH_TAC `read (memory :> bytes8 (s2n_sca_kex_gcc13_O2
      (s2n_sca_effv_gcc13_O2 (word 0:byte) csv csv i))) (s0:armstate) =
      (eph:num->byte) i` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (fun (asl,w) ->
    (MATCH_MP_TAC (MATCH_MP (el 0 s2n_hct_sk) (s2n_hct_ctx_of asl)) THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) (asl,w)));;
