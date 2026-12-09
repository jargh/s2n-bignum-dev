(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the K/T lemmas for the weak form of the curves recorded         *)
(* (s2n_chv2_kw_spec.ml): the proofs of s2n_chv2_kt_proof.ml that depend on  *)
(* the definition S2N_KT_CURS, copied as S2N_KW_... (the lemmas            *)
(* that do not depend on it are those of s2n_chv2_kt_proof.ml). The file is  *)
(* generated from s2n_chv2_kt_proof.ml.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_proof.ml";;

let S2N_KW_CURS_FRAME = prove
 (`!nc cp cid gs c c'.
     (!k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k)
     ==> (S2N_KW_CURS nc cp cid gs c' <=> S2N_KW_CURS nc cp cid gs c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_KW_CURS] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `k < 4` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[S2N_KT_SLOTS] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* All the frames of the invariant, for a list of ranges                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_FRAMES_STMT =
 `!w c c'. S2N_KT_SAME w c c'
    ==> (S2N_KT_DISJ (0,4) w
         ==> s2n_elp_bytes_gcc13_O2 c' 0 4 = s2n_elp_bytes_gcc13_O2 c 0 4 /\
             S2N_KT_WORD c' = S2N_KT_WORD c) /\
        (S2N_KT_DISJ (83,3) w
         ==> s2n_elp_bytes_gcc13_O2 c' 83 3 = s2n_elp_bytes_gcc13_O2 c 83 3) /\
        (S2N_KT_DISJ (163,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 163 1 = s2n_elp_bytes_gcc13_O2 c 163 1)
           /\
        (S2N_KT_DISJ (616,32) w
         ==> s2n_elp_bytes_gcc13_O2 c' 616 32 =
             s2n_elp_bytes_gcc13_O2 c 616 32 /\
             (!k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k) /\
             (!nc cp cid gs. S2N_KW_CURS nc cp cid gs c' <=>
                             S2N_KW_CURS nc cp cid gs c)) /\
        (S2N_KT_DISJ (600,8) w
         ==> s2n_elp_bytes_gcc13_O2 c' 600 8 = s2n_elp_bytes_gcc13_O2 c 600 8)
           /\
        (S2N_KT_DISJ (648,16) w
         ==> s2n_elp_bytes_gcc13_O2 c' 648 16 =
             s2n_elp_bytes_gcc13_O2 c 648 16 /\
             s2n_elp_bytes_gcc13_O2 c' 648 8 = s2n_elp_bytes_gcc13_O2 c 648 8
               /\
             s2n_elp_bytes_gcc13_O2 c' 656 8 = s2n_elp_bytes_gcc13_O2 c 656 8
               /\
             (!nc cp. S2N_KT_CUR0 nc cp c' <=> S2N_KT_CUR0 nc cp c) /\
             (!nc cp cid cnid kv ptf ks m.
                S2N_KT_KEYS nc cp cid cnid kv ptf ks c' m <=>
                S2N_KT_KEYS nc cp cid cnid kv ptf ks c m)) /\
        (S2N_KT_DISJ (664,8) w /\ S2N_KT_DISJ (672,8) w /\
         S2N_KT_DISJ (752,8) w /\ S2N_KT_DISJ (768,8) w /\
         S2N_KT_DISJ (776,8) w /\ S2N_KT_DISJ (856,8) w
         ==> (S2N_KT_KEMZ c' <=> S2N_KT_KEMZ c)) /\
        (S2N_KT_DISJ (1156,257) w
         ==> s2n_elp_bytes_gcc13_O2 c' 1156 257 =
             s2n_elp_bytes_gcc13_O2 c 1156 257 /\
             (!ss. S2N_KT_SIGS ss c' <=> S2N_KT_SIGS ss c)) /\
        (S2N_KT_DISJ (1412,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 1412 1 =
             s2n_elp_bytes_gcc13_O2 c 1412 1) /\
        (S2N_KT_DISJ (2028,4) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2028 4 =
             s2n_elp_bytes_gcc13_O2 c 2028 4) /\
        (S2N_KT_DISJ (2064,2) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2064 2 =
             s2n_elp_bytes_gcc13_O2 c 2064 2) /\
        (S2N_KT_DISJ (2088,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2088 1 =
             s2n_elp_bytes_gcc13_O2 c 2088 1) /\
        (S2N_KT_DISJ (2128,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2128 1 =
             s2n_elp_bytes_gcc13_O2 c 2128 1) /\
        (S2N_KT_DISJ (2383,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2383 1 =
             s2n_elp_bytes_gcc13_O2 c 2383 1) /\
        (S2N_KT_DISJ (2384,256) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2384 256 =
             s2n_elp_bytes_gcc13_O2 c 2384 256) /\
        (S2N_KT_DISJ (4120,4) w
         ==> s2n_elp_bytes_gcc13_O2 c' 4120 4 =
             s2n_elp_bytes_gcc13_O2 c 4120 4)`;;

let S2N_KW_FRAMES_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w:(num#num)list`; `c:num`; `c':num`] S2N_KT_FR_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC S2N_KT_WORD_FRAME THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `!k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KT_SLOTS_FRAME THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC S2N_KW_CURS_FRAME THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `S2N_KT_DISJ (648,8) w /\ S2N_KT_DISJ (656,8) w`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC S2N_KT_DISJ_SUB THEN
      MAP_EVERY EXISTS_TAC [`648`; `16`] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_KT_CUR0_FRAME THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_KT_KEYS_FRAME THEN
      ASM_SIMP_TAC[]];
    STRIP_TAC THEN MATCH_MP_TAC S2N_KT_KEMZ_FRAME THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC S2N_KT_SIGS_FRAME THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[]];;

let S2N_KW_FRAMES = prove (S2N_KW_FRAMES_STMT, S2N_KW_FRAMES_TAC);;

(* ------------------------------------------------------------------------- *)
(* The decomposition of one call of the loop                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_DECOMP_STMT =
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) j m c m' c1.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\ j < 20 /\
    (1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34) /\
    s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt j m c m' c1
    ==> ?c'. S2N_KT_OUT mdr d nc cp cid csz cnid kv ptf pt j c m c' m' /\
             S2N_KT_SAME S2N_KT_LOOPW c' c1 /\
             s2n_elp_bytes_gcc13_O2 c1 83 3 =
             (if S2N_KT_PRES pt j /\ ~(j = 14)
              then (s2n_extension_send_mark_gcc13_O2
                     (s2n_elp_bytes_gcc13_O2 c 83 3)
                     (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))) MOD 2 EXP 24
              else s2n_elp_bytes_gcc13_O2 c 83 3)`;;

let S2N_KW_DECOMP_PRE_TAC =
    REPEAT GEN_TAC THEN
    REWRITE_TAC[S2N_KW_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. k < 20 ==> (iana:num->int16) k = S2N_KT_IANA k
      /\ (resp:num->byte) k = S2N_KT_RESP k /\ (minv:num->int16) k =
      S2N_KT_MINV k` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. k < 20 ==> (iana:num->int16) k = S2N_KT_IANA k`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(iana:num->int16) j = S2N_KT_IANA j /\ (resp:num->byte) j =
      S2N_KT_RESP j /\ (minv:num->int16) j = S2N_KT_MINV j` STRIP_ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2
      (iana:num->int16) pt j) (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)) =
      s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))`
      ASSUME_TAC THENL [MATCH_MP_TAC S2N_KT_PPROC_J THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~bit 0 (s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2
      (S2N_KT_IANA j)))` ASSUME_TAC THENL [MATCH_MP_TAC S2N_KT_NOBIT THEN
      EXISTS_TAC `d:num->byte list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(val(s2n_elp_av_gcc13_O2 c) < val(S2N_KT_MINV j))`
      ASSUME_TAC THENL [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (SPEC_ALL
      S2N_KT_NOSKIP) |> fun th -> th) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL
      S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt j m c m' c1` THEN
    REWRITE_TAC[s2n_elg_step_gcc13_O2; s2n_elg_stept_gcc13_O2;
      s2n_epg_ok_gcc13_O2] THEN
    ASM_REWRITE_TAC[S2N_KT_PRES_J; S2N_KT_RESP_BIT];;

let S2N_KW_DECOMP = prove
 (S2N_KW_DECOMP_STMT,
  S2N_KW_DECOMP_PRE_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  ASM_CASES_TAC `S2N_KT_PRES pt j` THEN ASM_REWRITE_TAC[] THENL
   [S2N_KT_DECOMP_PRES_TAC; S2N_KT_DECOMP_ABS_TAC]);;

let S2N_KW_CURS_STEP = prove
 (`!nc (cp:num->int64) (cid:num->int16) gs c c'.
     S2N_KW_CURS nc cp cid gs c /\
     (!k. k < 4 ==> S2N_KT_SLOTS c' k =
                    s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (S2N_KT_SLOTS c) k)
     ==> S2N_KW_CURS nc cp cid gs c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KW_CURS nc cp cid gs c` THEN
  REWRITE_TAC[S2N_KW_CURS] THEN DISCH_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_curve_recorded_gcc13_O2;
              S2N_KT_SLOTS] THEN
  DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* the frames for the written ranges, as assumptions                       *)
let S2N_KW_FRAMES_FROM_SAME_TAC : tactic = fun (asl,w) ->
  let wl = kt_same_list asl in
  (MP_TAC(SPECL [wl; `c:num`; `c':num`] S2N_KW_FRAMES) THEN
   ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   REWRITE_TAC[S2N_KT_DISJ; S2N_KT_LOOPW] THEN CONV_TAC(DEPTH_CONV
     NUM_RED_CONV) THEN
   REWRITE_TAC[] THEN
   DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)) (asl,w);;

let S2N_KW_UNFOLD_INV0_TAC =
  kt_undisch_head "S2N_KW_INV0" THEN
  REWRITE_TAC[S2N_KW_INV0] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KW_INV0] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[];;

let S2N_KW_NC4_TAC =
  SUBGOAL_THEN `nc <= 4` ASSUME_TAC THENL
   [kt_undisch_head "S2N_KW_HYP" THEN
    REWRITE_TAC[S2N_KW_HYP; S2N_KW_ENTRY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_KW_CB_STMT_RS j =
  subst [mk_small_numeral j,`jj:num`]
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt jj m c /\
    S2N_KT_PRES pt jj /\
    S2N_KT_RS mdr d nc cp cid csz cnid kv ptf jj c m c' m'
    ==> S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt (SUC jj) m' c'`;;

let S2N_KW_CB_RS_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_KT_RS_UNFOLD_TAC THEN
  S2N_KW_FRAMES_FROM_SAME_TAC THEN S2N_KW_UNFOLD_INV0_TAC THEN
  S2N_KW_NC4_TAC THEN REPEAT CONJ_TAC;;

let S2N_KW_CB_STMT_MS j =
  subst [mk_small_numeral j,`jj:num`]
 `!(d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt jj m c /\
    ~S2N_KT_PRES pt jj /\ S2N_KT_MS jj c c' /\ m' = m
    ==> S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt (SUC jj) m' c'`;;

let S2N_KW_CB_MS_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_KT_MS_UNFOLD_TAC THEN
  S2N_KW_FRAMES_FROM_SAME_TAC THEN S2N_KW_UNFOLD_INV0_TAC THEN
  S2N_KW_NC4_TAC THEN REPEAT CONJ_TAC;;

let S2N_KW_J2_PRE_TAC =
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 ccx 648 8):int64 = word 0
    /\ word(s2n_elp_bytes_gcc13_O2 ccx 656 8):int64 = word 0
    /\ (s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 0 \/ s2n_elp_bytes_gcc13_O2 ccx
    4120 4 = 2)` (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [kt_undisch_head "S2N_KW_HYP" THEN REWRITE_TAC[S2N_KW_HYP; S2N_KW_ENTRY]
     THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 648 8 = s2n_elp_bytes_gcc13_O2 ccx 648
    8 /\ s2n_elp_bytes_gcc13_O2 c 656 8 = s2n_elp_bytes_gcc13_O2 ccx 656 8`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_648_SPLIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0
    /\ word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(exists ks vc. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[])
    /\ LENGTH vc = LENGTH ks /\ word(s2n_elp_bytes_gcc13_O2 c' 648 8):int64 =
    s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c) (word 0)
    (s2n_key_share_zip_gcc13_O2 ks vc)) /\ (!ks r. s2n_get_key_shares_gcc13_O2
    (d 2) = SOME(ks,r) ==> S2N_KT_KEYS nc cp cid cnid kv ptf ks c' m')` MP_TAC
    THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
     `word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0
     /\ word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0`))) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `ks:(int16#byte list)list`
    (X_CHOOSE_THEN `vc:bool list` STRIP_ASSUME_TAC)) ASSUME_TAC);;

(* ------------------------------------------------------------------------- *)
(* The callback step: the closers specific to a type                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_ENTRY_FACTS_TAC =
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 ccx 648 8):int64 = word 0
    /\ word(s2n_elp_bytes_gcc13_O2 ccx 656 8):int64 = word 0
    /\ (s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 0 \/ s2n_elp_bytes_gcc13_O2 ccx
    4120 4 = 2)` (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [kt_undisch_head "S2N_KW_HYP" THEN REWRITE_TAC[S2N_KW_HYP; S2N_KW_ENTRY]
     THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_KW_J1_CLOSERS =
 [MATCH_MP_TAC S2N_KW_CURS_STEP THEN EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[];
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `S2N_KT_SLOTS c' k = s2n_sg_curve_slot_gcc13_O2 nc cp cid
    (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS c) k` ASSUME_TAC THENL [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_KT_SLOTS c k = S2N_KT_SLOTS ccx k` ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_KT_CURVE_SLOT_PW THEN
    ASM_REWRITE_TAC[];
  STRIP_TAC THEN
  SUBGOAL_THEN `s2n_sg_curve_choice_gcc13_O2 nc (s2n_sg_curve_slot_gcc13_O2 nc
    cp cid (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS c)) =
    s2n_sg_curve_choice_gcc13_O2 nc (s2n_sg_curve_slot_gcc13_O2 nc cp cid
    (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS ccx))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_CHOICE_SLOTS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `exists gs r.
    s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r)`))) THEN
  ASM_REWRITE_TAC[];
  DISCH_TAC THEN
  SUBGOAL_THEN `~(exists gs r. s2n_get_supported_groups_gcc13_O2 (d 1) =
    SOME(gs,r))` ASSUME_TAC THENL
   [UNDISCH_TAC `~(S2N_KT_PRES pt 1 /\ (exists gs r.
     s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r)))` THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_KT_NOT_SOME) THEN
  ASM_SIMP_TAC[]];;

let S2N_KW_J2_TAC = S2N_KW_J2_PRE_TAC THENL S2N_KT_J2_CLOSERS;;

let S2N_KW_CB_RS_PROVE j extra =
  prove(S2N_KW_CB_STMT_RS j,
        S2N_KW_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN extra);;

let S2N_KW_HYP_TABLE = prove
 (`!n iana resp minv d pt ccx nc cp cid.
     S2N_KW_HYP n iana resp minv d pt ccx nc cp cid ==> S2N_KT_TABLE d pt`,
  REWRITE_TAC[S2N_KW_HYP] THEN MESON_TAC[]);;

(* the contradictory and the trivial cases                                 *)

let S2N_KW_CB_RS_17 = prove
 (S2N_KW_CB_STMT_RS 17,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num->byte list`; `pt:num`]
    S2N_KT_TABLE_NOED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_KW_HYP_TABLE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`; `ccx:num`; `nc:num`;
                          `cp:num->int64`; `cid:num->int16`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_KW_CB_RS_BAD j =
  prove
   (S2N_KW_CB_STMT_RS j,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    kt_undisch_head "S2N_KT_RS" THEN
    REWRITE_TAC[S2N_KT_RS] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[]);;

let S2N_KW_CB_MS_0 = prove
 (S2N_KW_CB_STMT_MS 0,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num->byte list`; `pt:num`] S2N_KT_TABLE_PRES0) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_KW_HYP_TABLE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`; `ccx:num`; `nc:num`;
                          `cp:num->int64`; `cid:num->int16`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_KW_CB_MS_1 = prove
 (S2N_KW_CB_STMT_MS 1,
  S2N_KW_CB_MS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  SUBGOAL_THEN `(d:num->byte list) 1 = []` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num->byte list`; `pt:num`; `1`] S2N_KT_TABLE_EMPTY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KW_HYP_TABLE THEN
        MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                              `minv:num->int16`; `ccx:num`; `nc:num`;
                              `cp:num->int64`; `cid:num->int16`] THEN
        ASM_REWRITE_TAC[];
        CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[S2N_KT_GROUPS_NIL] THEN
  REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_curve_recorded_gcc13_O2; MEM]
    THEN
  ASM_SIMP_TAC[]);;

let S2N_KW_CB_MS_2 = prove
 (S2N_KW_CB_STMT_MS 2,
  S2N_KW_CB_MS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  S2N_KW_ENTRY_FACTS_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 648 8 = s2n_elp_bytes_gcc13_O2 ccx 648
    8 /\ s2n_elp_bytes_gcc13_O2 c 656 8 = s2n_elp_bytes_gcc13_O2 ccx 656 8`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_648_SPLIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KW_CB_MS_17 = prove
 (S2N_KW_CB_STMT_MS 17,
  S2N_KW_CB_MS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  S2N_KW_ENTRY_FACTS_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_disj(concl th) && free_in `ccx:num` (concl th)
    && free_in `4120` (concl th) && not(free_in `c:num` (concl th) && free_in
    `val` (concl th)) then DISJ_CASES_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The callback step for each type                                           *)
(* ------------------------------------------------------------------------- *)

let kw_cb_rs_tac j =
  if j = 1 then S2N_KW_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THENL
    S2N_KW_J1_CLOSERS
  else if j = 2 then S2N_KW_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
    S2N_KW_J2_PRE_TAC THENL S2N_KT_J2_CLOSERS
  else if j = 4 then S2N_KW_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
    S2N_KT_J4_TAC
  else S2N_KW_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC;;

let kw_cb_rs = Array.init 20 (fun j ->
  if j = 17 then S2N_KW_CB_RS_17
  else if j = 15 || j = 19 then S2N_KW_CB_RS_BAD j
  else prove (S2N_KW_CB_STMT_RS j, kw_cb_rs_tac j));;

let kw_cb_ms = Array.init 20 (fun j ->
  if j = 0 then S2N_KW_CB_MS_0
  else if j = 1 then S2N_KW_CB_MS_1
  else if j = 2 then S2N_KW_CB_MS_2
  else if j = 17 then S2N_KW_CB_MS_17
  else prove
        (S2N_KW_CB_STMT_MS j, S2N_KW_CB_MS_TAC THEN TRY
          S2N_KT_FRAME_CLOSE_TAC));;

(* the statement of the step for the outcome relation, for the type j      *)

let S2N_KW_CB_STMT_OUT j =
  subst [mk_small_numeral j,`jj:num`]
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt jj m c /\
    S2N_KT_OUT mdr d nc cp cid csz cnid kv ptf pt jj c m c' m'
    ==> S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt (SUC jj) m' c'`;;

let kw_cb_out j =
  let pres = subst [mk_small_numeral j,`jj:num`] `S2N_KT_PRES pt jj` in
  prove
   (S2N_KW_CB_STMT_OUT j,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC pres THENL
     [kt_undisch_head "S2N_KT_OUT" THEN REWRITE_TAC[S2N_KT_OUT] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`;
                    `d:num->byte list`; `ccx:num`; `nc:num`;
                    `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                    `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                    `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                    `m:num`; `c:num`; `m':num`; `c':num`] kw_cb_rs.(j)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      kt_undisch_head "S2N_KT_OUT" THEN REWRITE_TAC[S2N_KT_OUT] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`d:num->byte list`; `ccx:num`; `nc:num`;
                    `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                    `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                    `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                    `m:num`; `c:num`; `m':num`; `c':num`] kw_cb_ms.(j)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let kw_cb_outs = Array.init 20 kw_cb_out;;

(* ------------------------------------------------------------------------- *)
(* The callback step for all types                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_CB_ALL = prove
 (`!j. j < 20
       ==> !(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
            (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
            (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
            pt n (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m'
              c'.
            S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\
            S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt j m c /\
            S2N_KT_OUT mdr d nc cp cid csz cnid kv ptf pt j c m c' m'
            ==> S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt (SUC j) m' c'`,
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  MAP_FIRST ACCEPT_TAC (Array.to_list kw_cb_outs));;

(* ------------------------------------------------------------------------- *)
(* The writes of the loop keep the invariant                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_LOOP_STMT i =
  subst [mk_small_numeral i,`ii:num`]
 `!(d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt m c c'.
    nc <= 4 /\ S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt ii m c /\
    S2N_KT_SAME S2N_KT_LOOPW c c'
    ==> S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt ii m c'`;;

let kw_loop i = prove
  (S2N_KW_LOOP_STMT i,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   S2N_KW_FRAMES_FROM_SAME_TAC THEN S2N_KW_UNFOLD_INV0_TAC THEN
   REPEAT CONJ_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC);;

let kw_loops = Array.init 21 kw_loop;;

(* ------------------------------------------------------------------------- *)
(* One step of the loop                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_LOOP_ALL = prove
 (`!i. i < 21
       ==> !(d:num->byte list) ccx nc
            (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
            (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
            pt m c c'.
            nc <= 4 /\ S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt i m c /\
            S2N_KT_SAME S2N_KT_LOOPW c c'
            ==> S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt i m c'`,
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  MAP_FIRST ACCEPT_TAC (Array.to_list kw_loops));;

let S2N_KW_HYP_NC4 = prove
 (`!n iana resp minv d pt ccx nc cp cid.
     S2N_KW_HYP n iana resp minv d pt ccx nc cp cid ==> nc <= 4`,
  REWRITE_TAC[S2N_KW_HYP; S2N_KW_ENTRY] THEN MESON_TAC[]);;

let S2N_KW_INV_163 = prove
 (`!d ccx nc cp cid csz cnid kv ptf pt j m c.
     S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt j m c
     ==> (1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34)`,
  REWRITE_TAC[S2N_KW_INV0] THEN MESON_TAC[]);;

let S2N_KW_STEP = prove
 (S2N_KW_STEP_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KW_INV d ccx nc cp cid csz cnid kv ptf pt j m c` THEN
  REWRITE_TAC[S2N_KW_INV] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `j:num`; `m:num`; `c:num`; `m':num`; `c1:num`] S2N_KW_DECOMP)
                  THEN
  SUBGOAL_THEN `1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_KW_INV_163 th)) THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(mdr:num->int64->num->(byte)list->bool) (m':num) = mdr (m:num)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_OUT_MDR THEN
    MAP_EVERY EXISTS_TAC [`d:num->byte list`; `nc:num`; `cp:num->int64`;
      `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
      `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
      `pt:num`; `j:num`; `c:num`; `c':num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_KW_INV] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* INV0 *)
    MP_TAC(SPEC `SUC j` S2N_KW_LOOP_ALL) THEN ANTS_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:num->byte list`; `ccx:num`; `nc:num`;
      `cp:num->int64`; `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
      `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
      `pt:num`; `m':num`; `c':num`; `c1:num`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KW_HYP_NC4 THEN
        MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                              `minv:num->int16`; `d:num->byte list`;
                              `pt:num`; `ccx:num`; `cp:num->int64`;
                              `cid:num->int16`] THEN ASM_REWRITE_TAC[];
        MP_TAC(SPEC `j:num` S2N_KW_CB_ALL) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`mdr:num->int64->num->(byte)list->bool`;
          `d:num->byte list`; `ccx:num`; `nc:num`; `cp:num->int64`;
          `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
          `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
          `pt:num`; `n:num`; `iana:num->int16`; `resp:num->byte`;
          `minv:num->int16`; `m:num`; `c:num`; `m':num`; `c':num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    (* BM *)
    MATCH_MP_TAC S2N_KT_BM_STEP THEN EXISTS_TAC `c:num` THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The initial state, the reachable states                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_INIT = prove
 (S2N_KW_INIT_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `S2N_KW_HYP n iana resp minv d pt ccx nc cp cid` THEN
  REWRITE_TAC[S2N_KW_HYP; S2N_KW_ENTRY] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KW_INV; S2N_KW_INV0; S2N_KT_BM; S2N_KT_SAME_REFL] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[S2N_KT_CUR0] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_KEYS] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         DISCH_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[DIV_0; ODD; LT] THEN NO_TAC]);;

let S2N_KW_REACH = prove
 (S2N_KW_REACH_STMT,
  REPEAT GEN_TAC THEN
  SPEC_TAC (`c':num`,`c':num`) THEN SPEC_TAC (`m':num`,`m':num`) THEN
  SPEC_TAC (`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_KW_INIT THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`] THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL
      S2N_KT_MW S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt ccx
      m0 (SUC i) m' c'` THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC))
      THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                  `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                  `csz:num->byte`; `cnid:num->int32`;
                  `kv:num->int64->kex_obj option`;
                  `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                  `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                  `i:num`; `m:num`; `c:num`; `m':num`; `c':num`]
                 S2N_KW_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_KW_CURS_ELEM = prove
 (`!nc (cp:num->int64) (cid:num->int16) gs c k.
     S2N_KW_CURS nc cp cid gs c /\ k < 4
     ==> word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8):int64 = word 0 \/
         ?i. i < nc /\ word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8) = cp i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KW_CURS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL [ASM_REWRITE_TAC[]; DISJ2_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The K/T lemma and the closure facts                                       *)
(* ------------------------------------------------------------------------- *)

let kw_slot_tac k =
  MP_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
    (SPECL [`val(ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
            `S2N_KT_GROUPS (d 1)`; `ccp:num`; mk_small_numeral k]
      S2N_KW_CURS_ELEM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

let S2N_KW_PURE = prove
 (S2N_KW_PURE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `m':num` THEN X_GEN_TAC `ccp:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n:num = 20` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KW_HYP n iana resp minv d pt ccx (val(ecnt:byte)) ecv
     eids` THEN
    REWRITE_TAC[S2N_KW_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `val(ecnt:byte)`; `ecv:num->int64`;
                `eids:num->int16`; `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `n:num`; `m:num`; `m':num`; `ccp:num`] S2N_KW_REACH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KW_INV] THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KW_INV0 d ccx (val(ecnt:byte)) ecv eids csz cnid kv ptf pt n
    m' ccp` THEN
  ASM_REWRITE_TAC[S2N_KW_INV0] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_KT_KEEPS_FROM_WALL THEN FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `S2N_KT_WORD ccp = S2N_KT_WORD ccx` THEN
    REWRITE_TAC[S2N_KT_WORD] THEN DISCH_THEN ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH (a_ss:int16
       list)`) THEN
      MP_TAC(ASSUME `s2n_elp_bytes_gcc13_O2 ccp 1412 1 <= 128`) THEN ARITH_TAC;
      MATCH_MP_TAC S2N_KT_SN_NUL THEN EXISTS_TAC `ccp:num` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `word(s2n_elp_bytes_gcc13_O2 ccp 163 1):byte = av0` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
      REPEAT CONJ_TAC THENL
       [kw_slot_tac 0; kw_slot_tac 1; kw_slot_tac 2; kw_slot_tac 3;
        UNDISCH_TAC `S2N_KT_CUR0 (val(ecnt:byte)) ecv ccp` THEN
        REWRITE_TAC[S2N_KT_CUR0] THEN ASM_REWRITE_TAC[]]]]);;
