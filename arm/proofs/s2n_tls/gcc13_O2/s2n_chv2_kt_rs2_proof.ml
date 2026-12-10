(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the lemmas of s2n_chv2_kt_rs2_spec.ml: the proofs of            *)
(* s2n_chv2_kt_proof.ml that depend on the summary S2N_KT_RS or on the       *)
(* invariant S2N_KT_INV0, copied with 2 appended to their names (and one     *)
(* more argument P after ptf); the step of the key share callback has no     *)
(* list of verdicts to choose. The file is generated from                    *)
(* s2n_chv2_kt_proof.ml. It also proves that RS2 is RS for the types         *)
(* other than 2, and implies it for the type 2.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_proof.ml";;

let S2N_KT_RS_SAME2 = prove
 (`!mdr d nc cp cid csz cnid kv ptf P j c m c' m'.
     S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P j c m c' m'
     ==> S2N_KT_SAME (S2N_KT_W j) c c'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_RS2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition of one call of the loop                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_DECOMP_STMT2 =
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (P:tls_prims) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) j m c m' c1.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\ j < 20 /\
    (1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34) /\
    s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt j m c m' c1
    ==> ?c'. S2N_KT_OUT2 mdr d nc cp cid csz cnid kv ptf P pt j c m c' m' /\
             S2N_KT_SAME S2N_KT_LOOPW c' c1 /\
             s2n_elp_bytes_gcc13_O2 c1 83 3 =
             (if S2N_KT_PRES pt j /\ ~(j = 14)
              then (s2n_extension_send_mark_gcc13_O2
                     (s2n_elp_bytes_gcc13_O2 c 83 3)
                     (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))) MOD 2 EXP 24
              else s2n_elp_bytes_gcc13_O2 c 83 3)`;;

let S2N_KT_DECOMP_PRE_TAC2 =
    REPEAT GEN_TAC THEN
    REWRITE_TAC[S2N_KT_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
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
     S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt j m c m'
       c1` THEN
    REWRITE_TAC[s2n_elg_step_gcc13_O2; s2n_elg_stept_gcc13_O2;
      s2n_epg_ok_gcc13_O2] THEN
    ASM_REWRITE_TAC[S2N_KT_PRES_J; S2N_KT_RESP_BIT];;

let S2N_KT_DECOMP_PRES_TAC2 =
  STRIP_TAC THEN EXISTS_TAC `c':num` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[S2N_KT_OUT2];
    ASM_REWRITE_TAC[s2n_epg_flag_gcc13_O2; s2n_epg_bitmap_offset_gcc13_O2;
                    S2N_KT_RESP_BIT] THEN
    MATCH_MP_TAC S2N_KT_SAME_FLAG2 THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[S2N_KT_ID_LT_J];
      MATCH_MP_TAC S2N_KT_SAME_BM THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c' 83 3 = s2n_elp_bytes_gcc13_O2 c 83
      3`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN EXISTS_TAC `S2N_KT_W j` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KT_RS_SAME2 THEN
        MAP_EVERY EXISTS_TAC [`mdr:num->int64->num->(byte)list->bool`;
          `d:num->byte list`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
          `csz:num->byte`; `cnid:num->int32`; `kv:num->int64->kex_obj option`;
          `ptf:num->byte list->byte list`; `P:tls_prims`; `m:num`; `m':num`]
            THEN
        ASM_REWRITE_TAC[];
        MP_TAC(SPEC `j:num` S2N_KT_W_83) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[];
        CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[s2n_epg_flag_gcc13_O2; S2N_KT_FLAG_83;
                    s2n_epg_bitmap_offset_gcc13_O2; S2N_KT_RESP_BIT] THEN
    ASM_CASES_TAC `j = 14` THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[S2N_KT_PUT_86_83; S2N_KT_PUT_83_83]];;

let S2N_KT_DECOMP_ABS_TAC2 =
  ASM_CASES_TAC `j = 14 /\ ~ODD(s2n_elp_bytes_gcc13_O2 c 80 3 DIV 2 EXP
    s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))` THENL
   [POP_ASSUM(fun th -> REWRITE_TAC[EQT_INTRO th] THEN ASSUME_TAC th) THEN
    STRIP_TAC THEN EXISTS_TAC `c:num` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[S2N_KT_OUT2; S2N_KT_MS; S2N_KT_SAME_REFL] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      S2N_KT_SUBST_VAR_TAC "c1" THEN
      REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN
      MATCH_MP_TAC S2N_KT_SAME_FLAG THEN ASM_SIMP_TAC[S2N_KT_ID_LT_J];
      S2N_KT_SUBST_VAR_TAC "c1" THEN
      REWRITE_TAC[s2n_epg_flag_gcc13_O2; S2N_KT_FLAG_83]];
    POP_ASSUM(fun th -> REWRITE_TAC[EQF_INTRO th] THEN ASSUME_TAC th) THEN
    STRIP_TAC THEN
    EXISTS_TAC `s2n_elp_put_gcc13_O2 c (S2N_KT_WO j) (S2N_KT_WL j) (S2N_KT_MW j
      c)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[S2N_KT_OUT2] THEN ASM_SIMP_TAC[S2N_KT_MS_PUT];
      S2N_KT_SUBST_VAR_TAC "c1" THEN
      REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN
      MATCH_MP_TAC S2N_KT_SAME_FLAG THEN ASM_SIMP_TAC[S2N_KT_ID_LT_J];
      S2N_KT_SUBST_VAR_TAC "c1" THEN
      REWRITE_TAC[s2n_epg_flag_gcc13_O2; S2N_KT_FLAG_83] THEN
      ASM_SIMP_TAC[S2N_KT_PUT_83]]];;

let S2N_KT_DECOMP2 = prove
 (S2N_KT_DECOMP_STMT2,
  S2N_KT_DECOMP_PRE_TAC2 THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  ASM_CASES_TAC `S2N_KT_PRES pt j` THEN ASM_REWRITE_TAC[] THENL
   [S2N_KT_DECOMP_PRES_TAC2; S2N_KT_DECOMP_ABS_TAC2]);;

let S2N_KT_UNFOLD_INV0_TAC2 =
  kt_undisch_head "S2N_KT_INV02" THEN
  REWRITE_TAC[S2N_KT_INV02] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KT_INV02] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[];;

let S2N_KT_CB_STMT_RS2 j =
  subst [mk_small_numeral j,`jj:num`]
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (P:tls_prims) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt jj m c /\
    S2N_KT_PRES pt jj /\
    S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P jj c m c' m'
    ==> S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt (SUC jj) m' c'`;;

(* unfold the relation of the callback: the SAME and the claims *)
let S2N_KT_RS_UNFOLD_TAC2 =
  kt_undisch_head "S2N_KT_RS2" THEN
  REWRITE_TAC[S2N_KT_RS2; S2N_KT_W] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

let S2N_KT_CB_RS_TAC2 =
  REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_KT_RS_UNFOLD_TAC2 THEN
  S2N_KT_FRAMES_FROM_SAME_TAC THEN S2N_KT_UNFOLD_INV0_TAC2 THEN
  S2N_KT_NC4_TAC THEN REPEAT CONJ_TAC;;

let S2N_KT_CB_STMT_MS2 j =
  subst [mk_small_numeral j,`jj:num`]
 `!(d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (P:tls_prims) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt jj m c /\
    ~S2N_KT_PRES pt jj /\ S2N_KT_MS jj c c' /\ m' = m
    ==> S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt (SUC jj) m' c'`;;

let S2N_KT_CB_MS_TAC2 =
  REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_KT_MS_UNFOLD_TAC THEN
  S2N_KT_FRAMES_FROM_SAME_TAC THEN S2N_KT_UNFOLD_INV0_TAC2 THEN
  S2N_KT_NC4_TAC THEN REPEAT CONJ_TAC;;

let S2N_KT_J2_PRE_TAC2 =
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 ccx 648 8):int64 = word 0
    /\ word(s2n_elp_bytes_gcc13_O2 ccx 656 8):int64 = word 0
    /\ (s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 0 \/ s2n_elp_bytes_gcc13_O2 ccx
    4120 4 = 2)` (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [kt_undisch_head "S2N_KT_HYP" THEN REWRITE_TAC[S2N_KT_HYP; S2N_KT_ENTRY]
     THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 648 8 = s2n_elp_bytes_gcc13_O2 ccx 648
    8 /\ s2n_elp_bytes_gcc13_O2 c 656 8 = s2n_elp_bytes_gcc13_O2 ccx 656 8`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_648_SPLIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0
    /\ word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(exists ks. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[])
 /\ word(s2n_elp_bytes_gcc13_O2 c' 648 8):int64 =
 s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c) (word 0)
 (s2n_key_share_zip_gcc13_O2 ks
   (MAP (\(g,k). tls_p_ptv P (tls_group_nid g) k) ks))) /\ (!ks r.
     s2n_get_key_shares_gcc13_O2
    (d 2) = SOME(ks,r) ==> S2N_KT_KEYS nc cp cid cnid kv ptf ks c' m')` MP_TAC
    THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
     `word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0
     /\ word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0`))) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `ks:(int16#byte
    list)list` STRIP_ASSUME_TAC) ASSUME_TAC);;

let S2N_KT_J4_TAC2 =
  FIRST
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
        `~(s2n_elp_bytes_gcc13_O2 c' 2128 1 = 0)`)) THENL
       [FIRST_ASSUM(fun a ->
          if concl a = `~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0)`
          then FIRST_X_ASSUM(fun th2 -> MP_TAC(MATCH_MP th2 a)) THEN
               DISCH_THEN ACCEPT_TAC
          else NO_TAC);
        (DISJ2_TAC THEN ASM_REWRITE_TAC[]) THEN NO_TAC]);
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0)
                     ==> s2n_elp_bytes_gcc13_O2 c' 2128 1 =
                         s2n_elp_bytes_gcc13_O2 c 2128 1`
      then MP_TAC th else NO_TAC) THEN
    (ASM_REWRITE_TAC[]) THEN NO_TAC;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`h:byte list`; `r:byte list`] th) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN ACCEPT_TAC])];;

let S2N_KT_J2_CLOSERS2 =
   [MATCH_MP_TAC S2N_KT_CUR0_KSC THEN
    MAP_EVERY EXISTS_TAC [`cid:num->int16`; `csz:num->byte`; `S2N_KT_SLOTS c`;
      `s2n_key_share_zip_gcc13_O2 ks (MAP (\(g,k). tls_p_ptv P (tls_group_nid
        g) k) ks)`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN EXISTS_TAC `ks:(int16#byte list)list` THEN ASM_REWRITE_TAC[]
      THEN
      ASM_SIMP_TAC[S2N_KT_KSC_SLOTS];
    FIRST_ASSUM ACCEPT_TAC;
    kt_find_assum (fun t -> is_disj t && free_in `c':num` t) THEN
    FIRST_X_ASSUM(fun th -> if is_disj(concl th) && free_in `c':num` (concl th)
      then DISJ_CASES_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(s2n_elp_bytes_gcc13_O2 c 4120 4 = 1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> if is_disj(concl th) && free_in `ccx:num` (concl
        th) && free_in `4120` (concl th) && not(free_in `c:num` (concl th) &&
        free_in `val` (concl th)) then DISJ_CASES_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
      `~(s2n_elp_bytes_gcc13_O2 c 4120 4 = 1)`))) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `33 < val(word(s2n_elp_bytes_gcc13_O2 c 163 1):byte) /\ bit 4
      (word(s2n_elp_bytes_gcc13_O2 c 2028 4):int32)` ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC
         NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `33 <
      val(word(s2n_elp_bytes_gcc13_O2 c 163 1):byte) /\ bit 4
      (word(s2n_elp_bytes_gcc13_O2 c 2028 4):int32)`))) THEN
    ASM_REWRITE_TAC[]];;

let S2N_KT_J2_TAC2 = S2N_KT_J2_PRE_TAC2 THENL S2N_KT_J2_CLOSERS2;;

let S2N_KT_CB_RS_PROVE2 j extra =
  prove(S2N_KT_CB_STMT_RS2 j,
        S2N_KT_CB_RS_TAC2 THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN extra);;

(* the contradictory and the trivial cases *)

let S2N_KT_CB_RS_172 = prove
 (S2N_KT_CB_STMT_RS2 17,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num->byte list`; `pt:num`]
    S2N_KT_TABLE_NOED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_KT_HYP_TABLE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`; `ccx:num`; `nc:num`;
                          `cp:num->int64`; `cid:num->int16`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_KT_CB_RS_BAD2 j =
  prove
   (S2N_KT_CB_STMT_RS2 j,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    kt_undisch_head "S2N_KT_RS2" THEN
    REWRITE_TAC[S2N_KT_RS2] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[]);;

let S2N_KT_CB_MS_02 = prove
 (S2N_KT_CB_STMT_MS2 0,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num->byte list`; `pt:num`] S2N_KT_TABLE_PRES0) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_KT_HYP_TABLE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`; `ccx:num`; `nc:num`;
                          `cp:num->int64`; `cid:num->int16`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_KT_CB_MS_12 = prove
 (S2N_KT_CB_STMT_MS2 1,
  S2N_KT_CB_MS_TAC2 THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  SUBGOAL_THEN `(d:num->byte list) 1 = []` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num->byte list`; `pt:num`; `1`] S2N_KT_TABLE_EMPTY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KT_HYP_TABLE THEN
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

let S2N_KT_CB_MS_22 = prove
 (S2N_KT_CB_STMT_MS2 2,
  S2N_KT_CB_MS_TAC2 THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  S2N_KT_ENTRY_FACTS_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 648 8 = s2n_elp_bytes_gcc13_O2 ccx 648
    8 /\ s2n_elp_bytes_gcc13_O2 c 656 8 = s2n_elp_bytes_gcc13_O2 ccx 656 8`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_648_SPLIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_CB_MS_172 = prove
 (S2N_KT_CB_STMT_MS2 17,
  S2N_KT_CB_MS_TAC2 THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  S2N_KT_ENTRY_FACTS_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_disj(concl th) && free_in `ccx:num` (concl th)
    && free_in `4120` (concl th) && not(free_in `c:num` (concl th) && free_in
    `val` (concl th)) then DISJ_CASES_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The callback step for each type                                           *)
(* ------------------------------------------------------------------------- *)

let kt_cb_rs_tac2 j =
  if j = 1 then S2N_KT_CB_RS_TAC2 THEN TRY S2N_KT_FRAME_CLOSE_TAC THENL
    S2N_KT_J1_CLOSERS
  else if j = 2 then S2N_KT_CB_RS_TAC2 THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
    S2N_KT_J2_PRE_TAC2 THENL S2N_KT_J2_CLOSERS2
  else if j = 4 then S2N_KT_CB_RS_TAC2 THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
    S2N_KT_J4_TAC2
  else S2N_KT_CB_RS_TAC2 THEN TRY S2N_KT_FRAME_CLOSE_TAC;;

let kt_cb_rs2 = Array.init 20 (fun j ->
  if j = 17 then S2N_KT_CB_RS_172
  else if j = 15 || j = 19 then S2N_KT_CB_RS_BAD2 j
  else prove (S2N_KT_CB_STMT_RS2 j, kt_cb_rs_tac2 j));;

let kt_cb_ms2 = Array.init 20 (fun j ->
  if j = 0 then S2N_KT_CB_MS_02
  else if j = 1 then S2N_KT_CB_MS_12
  else if j = 2 then S2N_KT_CB_MS_22
  else if j = 17 then S2N_KT_CB_MS_172
  else prove
        (S2N_KT_CB_STMT_MS2 j, S2N_KT_CB_MS_TAC2 THEN TRY
          S2N_KT_FRAME_CLOSE_TAC));;

(* the statement of the step for the outcome relation, for the type j *)

let S2N_KT_CB_STMT_OUT2 j =
  subst [mk_small_numeral j,`jj:num`]
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (P:tls_prims) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt jj m c /\
    S2N_KT_OUT2 mdr d nc cp cid csz cnid kv ptf P pt jj c m c' m'
    ==> S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt (SUC jj) m' c'`;;

let kt_cb_out2 j =
  let pres = subst [mk_small_numeral j,`jj:num`] `S2N_KT_PRES pt jj` in
  prove
   (S2N_KT_CB_STMT_OUT2 j,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC pres THENL
     [kt_undisch_head "S2N_KT_OUT2" THEN REWRITE_TAC[S2N_KT_OUT2] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`;
                    `d:num->byte list`; `ccx:num`; `nc:num`;
                    `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                    `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                    `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                      `n:num`;
                    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                    `m:num`; `c:num`; `m':num`; `c':num`] kt_cb_rs2.(j)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      kt_undisch_head "S2N_KT_OUT2" THEN REWRITE_TAC[S2N_KT_OUT2] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`d:num->byte list`; `ccx:num`; `nc:num`;
                    `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                    `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                    `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                      `n:num`;
                    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                    `m:num`; `c:num`; `m':num`; `c':num`] kt_cb_ms2.(j)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let kt_cb_outs2 = Array.init 20 kt_cb_out2;;

(* ------------------------------------------------------------------------- *)
(* The callback step for all types                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_CB_ALL2 = prove
 (`!j. j < 20
       ==> !(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
            (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
            (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
            (P:tls_prims)
            pt n (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m'
              c'.
            S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
            S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt j m c /\
            S2N_KT_OUT2 mdr d nc cp cid csz cnid kv ptf P pt j c m c' m'
            ==> S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt (SUC j) m'
              c'`,
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  MAP_FIRST ACCEPT_TAC (Array.to_list kt_cb_outs2));;

(* ------------------------------------------------------------------------- *)
(* The writes of the loop keep the invariant                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_LOOP_STMT2 i =
  subst [mk_small_numeral i,`ii:num`]
 `!(d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (P:tls_prims) pt m c c'.
    nc <= 4 /\ S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt ii m c /\
    S2N_KT_SAME S2N_KT_LOOPW c c'
    ==> S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt ii m c'`;;

let kt_loop2 i = prove
  (S2N_KT_LOOP_STMT2 i,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   S2N_KT_FRAMES_FROM_SAME_TAC THEN S2N_KT_UNFOLD_INV0_TAC2 THEN
   REPEAT CONJ_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC);;

let kt_loops2 = Array.init 21 kt_loop2;;

(* ------------------------------------------------------------------------- *)
(* One step of the loop                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_LOOP_ALL2 = prove
 (`!i. i < 21
       ==> !(d:num->byte list) ccx nc
            (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
            (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
            (P:tls_prims)
            pt m c c'.
            nc <= 4 /\ S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt i m c
              /\
            S2N_KT_SAME S2N_KT_LOOPW c c'
            ==> S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt i m c'`,
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  MAP_FIRST ACCEPT_TAC (Array.to_list kt_loops2));;

let S2N_KT_OUT_MDR2 = prove
 (`!(mdr:num->int64->num->(byte)list->bool) d nc cp cid csz cnid kv ptf P pt j
    c m c' m'.
     S2N_KT_OUT2 mdr d nc cp cid csz cnid kv ptf P pt j c m c' m'
     ==> mdr m' = mdr m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_OUT2] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[S2N_KT_RS2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_KT_INV_1632 = prove
 (`!d ccx nc cp cid csz cnid kv ptf P pt j m c.
     S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt j m c
     ==> (1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34)`,
  REWRITE_TAC[S2N_KT_INV02] THEN MESON_TAC[]);;

let S2N_KT_STEP2 = prove
 (S2N_KT_STEP_STMT2,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KT_INV2 d ccx nc cp cid csz cnid kv ptf P pt j m c` THEN
  REWRITE_TAC[S2N_KT_INV2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                  `n:num`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `j:num`; `m:num`; `c:num`; `m':num`; `c1:num`] S2N_KT_DECOMP2)
                  THEN
  SUBGOAL_THEN `1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_KT_INV_1632 th)) THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(mdr:num->int64->num->(byte)list->bool) (m':num) = mdr (m:num)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_OUT_MDR2 THEN
    MAP_EVERY EXISTS_TAC [`d:num->byte list`; `nc:num`; `cp:num->int64`;
      `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
      `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
        `P:tls_prims`;
      `pt:num`; `j:num`; `c:num`; `c':num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_INV2] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* INV0 *)
    MP_TAC(SPEC `SUC j` S2N_KT_LOOP_ALL2) THEN ANTS_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:num->byte list`; `ccx:num`; `nc:num`;
      `cp:num->int64`; `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
      `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
        `P:tls_prims`;
      `pt:num`; `m':num`; `c':num`; `c1:num`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KT_HYP_NC4 THEN
        MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                              `minv:num->int16`; `d:num->byte list`;
                              `pt:num`; `ccx:num`; `cp:num->int64`;
                              `cid:num->int16`] THEN ASM_REWRITE_TAC[];
        MP_TAC(SPEC `j:num` S2N_KT_CB_ALL2) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`mdr:num->int64->num->(byte)list->bool`;
          `d:num->byte list`; `ccx:num`; `nc:num`; `cp:num->int64`;
          `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
          `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
            `P:tls_prims`;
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

let S2N_KT_INIT2 = prove
 (S2N_KT_INIT_STMT2,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `S2N_KT_HYP n iana resp minv d pt ccx nc cp cid` THEN
  REWRITE_TAC[S2N_KT_HYP; S2N_KT_ENTRY] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KT_INV2; S2N_KT_INV02; S2N_KT_BM; S2N_KT_SAME_REFL] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[S2N_KT_CUR0] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_KEYS] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         DISCH_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[DIV_0; ODD; LT] THEN NO_TAC]);;

let S2N_KT_REACH2 = prove
 (S2N_KT_REACH_STMT2,
  REPEAT GEN_TAC THEN
  SPEC_TAC (`c':num`,`c':num`) THEN SPEC_TAC (`m':num`,`m':num`) THEN
  SPEC_TAC (`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_KT_INIT2 THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`] THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL
      S2N_KT_MW S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt ccx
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
                  `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                    `n:num`;
                  `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                  `i:num`; `m:num`; `c:num`; `m':num`; `c':num`]
                 S2N_KT_STEP2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_KT_PURE2 = prove
 (S2N_KT_PURE_STMT2,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `m':num` THEN X_GEN_TAC `ccp:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n:num = 20` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_HYP n iana resp minv d pt ccx (val(ecnt:byte)) ecv
     eids` THEN
    REWRITE_TAC[S2N_KT_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `val(ecnt:byte)`; `ecv:num->int64`;
                `eids:num->int16`; `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                  `n:num`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `n:num`; `m:num`; `m':num`; `ccp:num`] S2N_KT_REACH2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_INV2] THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KT_INV02 d ccx (val(ecnt:byte)) ecv eids csz cnid kv ptf P
    pt n
    m' ccp` THEN
  ASM_REWRITE_TAC[S2N_KT_INV02] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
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
       [kt_slot_tac 0; kt_slot_tac 1; kt_slot_tac 2; kt_slot_tac 3;
        UNDISCH_TAC `S2N_KT_CUR0 (val(ecnt:byte)) ecv ccp` THEN
        REWRITE_TAC[S2N_KT_CUR0] THEN ASM_REWRITE_TAC[]]]]);;

let S2N_KT_CLOSURE2 = prove
 (S2N_KT_CLOSURE_STMT2,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `m':num` THEN X_GEN_TAC `ccp:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n:num = 20 /\ (!k. k < 20 ==> (iana:num->int16) k = S2N_KT_IANA
    k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_HYP n iana resp minv d pt ccx (val(ecnt:byte)) ecv
     eids` THEN
    REWRITE_TAC[S2N_KT_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `val(ecnt:byte)`; `ecv:num->int64`;
                `eids:num->int16`; `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                  `n:num`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `n:num`; `m:num`; `m':num`; `ccp:num`] S2N_KT_REACH2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_INV2] THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KT_INV02 d ccx (val(ecnt:byte)) ecv eids csz cnid kv ptf P
    pt n
    m' ccp` THEN
  ASM_REWRITE_TAC[S2N_KT_INV02] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  UNDISCH_TAC `S2N_KT_BM pt n ccp` THEN ASM_REWRITE_TAC[S2N_KT_BM] THEN
  DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC;
         X_GEN_TAC `j:num` THEN STRIP_TAC THEN
         FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
         SUBGOAL_THEN `(iana:num->int16) j = S2N_KT_IANA j` MP_TAC THENL
          [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
         DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* RS2 is RS for the types other than 2, 3 and 4.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_RS2_EQ_RS = prove
 (`!mdr d nc cp cid csz cnid kv ptf P j c m c' m'.
     ~(j = 2) /\ ~(j = 3) /\ ~(j = 4)
     ==> (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P j c m c' m' <=>
          S2N_KT_RS mdr d nc cp cid csz cnid kv ptf j c m c' m')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_KT_RS2; S2N_KT_RS] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The blobs of the KEM groups of the client (784..855) and the word at 864  *)
(* are not written before the key share callback: if they are 0 at the entry *)
(* of the loop they are 0 in every state reached after at most two calls.    *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_KEMB_DISJ = prove
 (`!j. j <= 1
       ==> S2N_KT_DISJ (784,72) (S2N_KT_W j) /\
           S2N_KT_DISJ (864,8) (S2N_KT_W j) /\
           S2N_KT_DISJ (784,72) (S2N_KT_WM j) /\
           S2N_KT_DISJ (864,8) (S2N_KT_WM j)`,
  REWRITE_TAC[ARITH_RULE `j <= 1 <=> j < 2`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  S2N_KT_EVAL_TAC [S2N_KT_DISJ; S2N_KT_W; S2N_KT_WM]);;

let S2N_KT_KEMB_DISJ_LOOPW = prove
 (`S2N_KT_DISJ (784,72) S2N_KT_LOOPW /\ S2N_KT_DISJ (864,8) S2N_KT_LOOPW`,
  S2N_KT_EVAL_TAC [S2N_KT_DISJ; S2N_KT_LOOPW]);;

let S2N_KT_KEMB_FROM_SAME = prove
 (`!w c c'.
     S2N_KT_SAME w c c' /\ S2N_KT_DISJ (784,72) w /\ S2N_KT_DISJ (864,8) w /\
     s2n_elp_bytes_gcc13_O2 c 784 72 = 0 /\ s2n_elp_bytes_gcc13_O2 c 864 8 = 0
     ==> s2n_elp_bytes_gcc13_O2 c' 784 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c' 864 8 = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`72`; `w:(num#num)list`; `c:num`; `c':num`; `784`]
      S2N_KT_BYTES_FROM_SAME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`8`; `w:(num#num)list`; `c:num`; `c':num`; `864`]
      S2N_KT_BYTES_FROM_SAME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

(* one step: the call of the type j <= 1 and the writes of the loop *)

let S2N_KT_KEMB_STEP = prove
 (`!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
    (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims) pt n (iana:num->int16) (resp:num->byte) (minv:num->int16)
    j m c m' c1.
     S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\ j <= 1 /\
     (1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34) /\
     s2n_elp_bytes_gcc13_O2 c 784 72 = 0 /\
     s2n_elp_bytes_gcc13_O2 c 864 8 = 0 /\
     s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
      S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt j m c m' c1
     ==> s2n_elp_bytes_gcc13_O2 c1 784 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c1 864 8 = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                `n:num`; `iana:num->int16`; `resp:num->byte`;
                `minv:num->int16`; `j:num`; `m:num`; `c:num`; `m':num`;
                `c1:num`] S2N_KT_DECOMP2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `j:num` S2N_KT_KEMB_DISJ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c2 784 72 = 0 /\
                s2n_elp_bytes_gcc13_O2 c2 864 8 = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_OUT2 mdr d nc cp cid csz cnid kv ptf P pt j c m c2 m'`
    THEN REWRITE_TAC[S2N_KT_OUT2] THEN COND_CASES_TAC THENL
     [DISCH_THEN(fun th ->
        MP_TAC(SPECL [`S2N_KT_W j`; `c:num`; `c2:num`]
                     S2N_KT_KEMB_FROM_SAME) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC S2N_KT_RS_SAME2 THEN
          MAP_EVERY EXISTS_TAC [`mdr:num->int64->num->(byte)list->bool`;
            `d:num->byte list`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
            `csz:num->byte`; `cnid:num->int32`;
            `kv:num->int64->kex_obj option`;
            `ptf:num->byte list->byte list`; `P:tls_prims`; `m:num`;
            `m':num`] THEN ACCEPT_TAC th;
          DISCH_THEN ACCEPT_TAC]);
      REWRITE_TAC[S2N_KT_MS] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`S2N_KT_WM j`; `c:num`; `c2:num`]
                   S2N_KT_KEMB_FROM_SAME) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`S2N_KT_LOOPW`; `c2:num`; `c1:num`]
              S2N_KT_KEMB_FROM_SAME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC S2N_KT_KEMB_DISJ_LOOPW THEN REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_KT_KEMB2 = prove
 (`!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
    (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims) pt n (iana:num->int16) (resp:num->byte) (minv:num->int16)
    m0 i m' c'.
     S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\ i <= 2 /\
     s2n_elp_bytes_gcc13_O2 ccx 784 72 = 0 /\
     s2n_elp_bytes_gcc13_O2 ccx 864 8 = 0 /\
     s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
      S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt ccx m0 i m'
      c'
     ==> s2n_elp_bytes_gcc13_O2 c' 784 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c' 864 8 = 0`,
  REPEAT GEN_TAC THEN
  SPEC_TAC (`c':num`,`c':num`) THEN SPEC_TAC (`m':num`,`m':num`) THEN
  SPEC_TAC (`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) =
                "s2n_elg_reach_gcc13_O2" with Failure _ -> false)
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `i <= 1` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`;
                  `d:num->byte list`; `ccx:num`; `nc:num`;
                  `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                  `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                  `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                  `n:num`; `iana:num->int16`; `resp:num->byte`;
                  `minv:num->int16`; `i:num`; `m0:num`; `m:num`; `c:num`]
                 S2N_KT_REACH2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[S2N_KT_INV2] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_KT_INV_1632 o CONJUNCT1) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`;
                  `d:num->byte list`; `ccx:num`; `nc:num`;
                  `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                  `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                  `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                  `n:num`; `iana:num->int16`; `resp:num->byte`;
                  `minv:num->int16`; `i:num`; `m:num`; `c:num`; `m':num`;
                  `c':num`] S2N_KT_KEMB_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* With the clause of the type 2 of S2N_KT_RS2 (the blobs are not changed),  *)
(* they are 0 in every state of the loop if they are 0 at its entry: the     *)
(* writes of the types other than 2 and of the if_missing functions avoid    *)
(* them.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_KEMB_DISJ_ALL = prove
 (`!j. j < 20
       ==> (~(j = 2) ==> S2N_KT_DISJ (784,72) (S2N_KT_W j) /\
                         S2N_KT_DISJ (864,8) (S2N_KT_W j)) /\
           S2N_KT_DISJ (784,72) (S2N_KT_WM j) /\
           S2N_KT_DISJ (864,8) (S2N_KT_WM j)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  S2N_KT_EVAL_TAC [S2N_KT_DISJ; S2N_KT_W; S2N_KT_WM]);;

(* one step of any type j < 20 *)

let S2N_KT_KEMB_STEP_ALL = prove
 (`!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
    (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims) pt n (iana:num->int16) (resp:num->byte) (minv:num->int16)
    j m c m' c1.
     S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\ j < 20 /\
     (1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34) /\
     s2n_elp_bytes_gcc13_O2 c 784 72 = 0 /\
     s2n_elp_bytes_gcc13_O2 c 864 8 = 0 /\
     s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
      S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt j m c m' c1
     ==> s2n_elp_bytes_gcc13_O2 c1 784 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c1 864 8 = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                `n:num`; `iana:num->int16`; `resp:num->byte`;
                `minv:num->int16`; `j:num`; `m:num`; `c:num`; `m':num`;
                `c1:num`] S2N_KT_DECOMP2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `j:num` S2N_KT_KEMB_DISJ_ALL) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c2 784 72 = 0 /\
                s2n_elp_bytes_gcc13_O2 c2 864 8 = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_OUT2 mdr d nc cp cid csz cnid kv ptf P pt j c m c2 m'`
    THEN REWRITE_TAC[S2N_KT_OUT2] THEN COND_CASES_TAC THENL
     [ASM_CASES_TAC `j = 2` THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN
         `s2n_elp_bytes_gcc13_O2 c2 784 72 = s2n_elp_bytes_gcc13_O2 c 784 72
          /\ s2n_elp_bytes_gcc13_O2 c2 864 8 = s2n_elp_bytes_gcc13_O2 c 864 8`
        MP_TAC THENL
         [UNDISCH_TAC
           `S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P j c m c2 m'` THEN
          FIRST_X_ASSUM(fun th -> if concl th = `j = 2`
                                  then SUBST_ALL_TAC th else NO_TAC) THEN
          REWRITE_TAC[S2N_KT_RS2] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
          REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        DISCH_THEN(fun th ->
          FIRST_X_ASSUM(fun a ->
            if is_imp(concl a) && lhand(concl a) = `~(j = 2)` then
              (let dd = MP a (ASSUME `~(j = 2)`) in
               ACCEPT_TAC
                (MP (SPECL [`S2N_KT_W j`; `c:num`; `c2:num`]
                           S2N_KT_KEMB_FROM_SAME)
                    (end_itlist CONJ
                      [MATCH_MP S2N_KT_RS_SAME2 th; CONJUNCT1 dd;
                       CONJUNCT2 dd;
                       ASSUME `s2n_elp_bytes_gcc13_O2 c 784 72 = 0`;
                       ASSUME `s2n_elp_bytes_gcc13_O2 c 864 8 = 0`])))
            else NO_TAC))];
      REWRITE_TAC[S2N_KT_MS] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`S2N_KT_WM j`; `c:num`; `c2:num`]
                   S2N_KT_KEMB_FROM_SAME) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`S2N_KT_LOOPW`; `c2:num`; `c1:num`]
              S2N_KT_KEMB_FROM_SAME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC S2N_KT_KEMB_DISJ_LOOPW THEN REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_KT_KEMB_ALL = prove
 (`!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
    (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims) pt n (iana:num->int16) (resp:num->byte) (minv:num->int16)
    m0 i m' c'.
     S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\ i <= 20 /\
     s2n_elp_bytes_gcc13_O2 ccx 784 72 = 0 /\
     s2n_elp_bytes_gcc13_O2 ccx 864 8 = 0 /\
     s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
      S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt ccx m0 i m'
      c'
     ==> s2n_elp_bytes_gcc13_O2 c' 784 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c' 864 8 = 0`,
  REPEAT GEN_TAC THEN
  SPEC_TAC (`c':num`,`c':num`) THEN SPEC_TAC (`m':num`,`m':num`) THEN
  SPEC_TAC (`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) =
                "s2n_elg_reach_gcc13_O2" with Failure _ -> false)
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `i <= 20 /\ i < 20` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`;
                  `d:num->byte list`; `ccx:num`; `nc:num`;
                  `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                  `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                  `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                  `n:num`; `iana:num->int16`; `resp:num->byte`;
                  `minv:num->int16`; `i:num`; `m0:num`; `m:num`; `c:num`]
                 S2N_KT_REACH2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[S2N_KT_INV2] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_KT_INV_1632 o CONJUNCT1) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`;
                  `d:num->byte list`; `ccx:num`; `nc:num`;
                  `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                  `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                  `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                  `n:num`; `iana:num->int16`; `resp:num->byte`;
                  `minv:num->int16`; `i:num`; `m:num`; `c:num`; `m':num`;
                  `c':num`] S2N_KT_KEMB_STEP_ALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The four KEM regions of the connection: the three blobs and the key       *)
(* slot of the server's KEM group (680..751 and 760) and of the client's     *)
(* (784..855 and 864) are zero in every state of the loop if they are zero   *)
(* at its entry: the client's by S2N_KT_KEMB_ALL, the server's because they  *)
(* are outside the ranges that the loop writes (S2N_KT_WALL).                *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_KEM4_DISJ_WALL = prove
 (`S2N_KT_DISJ (680,72) S2N_KT_WALL /\ S2N_KT_DISJ (760,8) S2N_KT_WALL`,
  S2N_KT_EVAL_TAC [S2N_KT_DISJ; S2N_KT_WALL]);;

let S2N_KT_KEM4_SAME = prove
 (`!w c c'.
     S2N_KT_SAME w c c' /\ S2N_KT_DISJ (680,72) w /\ S2N_KT_DISJ (760,8) w /\
     s2n_elp_bytes_gcc13_O2 c 680 72 = 0 /\ s2n_elp_bytes_gcc13_O2 c 760 8 = 0
     ==> s2n_elp_bytes_gcc13_O2 c' 680 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c' 760 8 = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`72`; `w:(num#num)list`; `c:num`; `c':num`; `680`]
      S2N_KT_BYTES_FROM_SAME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`8`; `w:(num#num)list`; `c:num`; `c':num`; `760`]
      S2N_KT_BYTES_FROM_SAME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

let S2N_KT_KEM4_ALL = prove
 (`!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
    (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims) pt n (iana:num->int16) (resp:num->byte) (minv:num->int16)
    m0 i m' c'.
     S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\ i <= 20 /\
     s2n_elp_bytes_gcc13_O2 ccx 680 72 = 0 /\
     s2n_elp_bytes_gcc13_O2 ccx 760 8 = 0 /\
     s2n_elp_bytes_gcc13_O2 ccx 784 72 = 0 /\
     s2n_elp_bytes_gcc13_O2 ccx 864 8 = 0 /\
     s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
      S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt ccx m0 i m'
      c'
     ==> s2n_elp_bytes_gcc13_O2 c' 680 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c' 760 8 = 0 /\
         s2n_elp_bytes_gcc13_O2 c' 784 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c' 864 8 = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                `n:num`; `iana:num->int16`; `resp:num->byte`;
                `minv:num->int16`; `m0:num`; `i:num`; `m':num`; `c':num`]
               S2N_KT_KEMB_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                `n:num`; `iana:num->int16`; `resp:num->byte`;
                `minv:num->int16`; `i:num`; `m0:num`; `m':num`; `c':num`]
               S2N_KT_REACH2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[S2N_KT_INV2] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[S2N_KT_INV02] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`S2N_KT_WALL`; `ccx:num`; `c':num`] S2N_KT_KEM4_SAME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC S2N_KT_KEM4_DISJ_WALL THEN REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[]);;
