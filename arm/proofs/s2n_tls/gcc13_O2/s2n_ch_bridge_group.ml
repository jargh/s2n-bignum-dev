(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The key exchange group that s2n_process_client_hello stores is legal      *)
(* for the hello and the configuration (lemmas only, no machine code). The   *)
(* group is the curve whose pointer the function leaves at                   *)
(* s2n_connection__kex_params__server_ecc_evp_params__negotiated_curve       *)
(* (conn + 600): the post of s2n_process_client_hello_spec.ml gives it as    *)
(* the value that the key share selection                                    *)
(* (s2n_extensions_server_key_share_select_spec.ml, kind kd) leaves, 0 for   *)
(* the kinds 1 and 2 (hybrid groups, which the configuration of the scope    *)
(* does not have), the client's curve cc for the kind 3, the curve x2 of     *)
(* the strongly preferred group for the kind 4 and the server's curve sc     *)
(* otherwise (S2N_CHB_CURVE_STORED reads it from the pieces of the post).    *)
(* The curves that can occur are those that                                  *)
(* s2n_client_supported_groups_recv records for the groups gs of the         *)
(* client (the slots p0 to p3 and the choice sc:                             *)
(* s2n_sg_curve_slot_gcc13_O2 and s2n_sg_curve_choice_gcc13_O2 of            *)
(* s2n_client_supported_groups_recv_spec.ml) and the curve that              *)
(* s2n_client_key_share_recv keeps (s2n_key_share_curve_gcc13_O2):           *)
(* S2N_CHB_KS_CURVE_CLOSURE and S2N_CHB_SLOT_PROPS show that each of them    *)
(* is NULL or a curve ecv j of the configuration whose code eids j is in     *)
(* gs, and S2N_CHB_GROUP_LEGAL that the curve stored is not NULL and is      *)
(* such a curve (with S2N_SKSEL_SUPPORTED and S2N_SKSEL_SELECTED of the      *)
(* selection's spec); S2N_CHB_GROUP_CODE and S2N_CHB_CFG_GROUPS give that    *)
(* the code read at the pointer is in the groups of the configuration        *)
(* (s2n_codes_rel of s2n_cfg_rel) and has a libcrypto NID (the table fact    *)
(* s2n_chb_curve_table: the curves of the ECC preferences of the image are   *)
(* the four of tls_group_nid). S2N_CHB_GROUP_CHOICE is the lemma for a       *)
(* caller: tls_group_legal of the code at the stored pointer. The            *)
(* hypotheses that the caller supplies besides the facts of the post are     *)
(* the effects of the callbacks on the connection (the slots, sc and cc as   *)
(* functions of the client's list gs and shares zs: the lemmas S2N_CD5_*     *)
(* of the discharge files give them), no hybrid group (skg and ckg are       *)
(* NULL: the policy of the scope has no KEM groups), and a condition on      *)
(* the slots that the previous ClientHello left (oldc: NULL for a new        *)
(* connection; after a HelloRetryRequest the slots of the first              *)
(* ClientHello stay: they are curves of groups of the first hello's          *)
(* supported_groups, which are those of the second hello because             *)
(* s2n_parse_client_hello compares the two hellos,                           *)
(* s2n_pch_retry_ok_gcc13_O2: the bytes of every extension of the first      *)
(* one but pre_shared_key, early_data, supported_versions, cookie and        *)
(* key_share are the same in the second).                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_internal.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 1. The slots that the supported_groups callback records and the      *)
(* curve that the key_share callback keeps.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_SLOT_PROPS = prove
 (`!nc (cp:num->int64) (cid:num->int16) (gs:int16 list) (oldc:num->int64) j.
     (!i. oldc i = word 0 \/ (i < nc /\ oldc i = cp i /\ MEM (cid i) gs))
     ==> (~(s2n_sg_curve_slot_gcc13_O2 nc cp cid gs oldc j = word 0)
          ==> j < nc /\
              s2n_sg_curve_slot_gcc13_O2 nc cp cid gs oldc j = cp j /\
              MEM (cid j) gs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_curve_recorded_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let S2N_CHB_CURVE_CHOICE = prove
 (`!nc (cslot:num->int64).
     s2n_sg_curve_choice_gcc13_O2 nc cslot = word 0 \/
     ?j. j < nc /\ ~(cslot j = word 0) /\
         s2n_sg_curve_choice_gcc13_O2 nc cslot = cslot j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sg_curve_choice_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPEC `\j. j < nc /\ ~((cslot:num->int64) j = word 0)` MINIMAL) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `(minimal) (\j. j < nc /\
                ~((cslot:num->int64) j = word 0))` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REWRITE_TAC[]]);;

let S2N_CHB_KS_STEP_CLOSURE = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (cslot:num->int64)
    (P:int64->bool) cc g (k:byte list) (b:bool).
     (!j. ~(cslot j = word 0) ==> j < nc /\ P(cp j)) /\
     (cc = word 0 \/ P cc)
     ==> s2n_key_share_curve_step_gcc13_O2 nc cp cid csz cslot cc (g,k,b) =
           word 0 \/
         P(s2n_key_share_curve_step_gcc13_O2 nc cp cid csz cslot cc (g,k,b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "CC")) THEN
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `J = s2n_key_share_first_gcc13_O2 nc
      (\j. (cp:num->int64) j = cc \/ ~((cslot:num->int64) j = word 0) /\
           (cid:num->int16) j = g)` THEN
  COND_CASES_TAC THENL
   [DISJ2_TAC THEN
    MP_TAC(SPECL [`nc:num`;
      `\j. (cp:num->int64) j = cc \/ ~((cslot:num->int64) j = word 0) /\
           (cid:num->int16) j = g`] S2N_KEY_SHARE_FIRST_GCC13_O2_PROPS) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[];
    USE_THEN "CC" (fun th -> ASM_REWRITE_TAC[th])]);;

let S2N_CHB_KS_CURVE_CLOSURE = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (cslot:num->int64)
    (P:int64->bool) (zs:(int16#byte list#bool)list) cc.
     (!j. ~(cslot j = word 0) ==> j < nc /\ P(cp j)) /\
     (cc = word 0 \/ P cc)
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc zs = word 0 \/
         P(s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc zs)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`cc:int64`,`cc:int64`) THEN
  SPEC_TAC(`zs:(int16#byte list#bool)list`,
           `zs:(int16#byte list#bool)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_key_share_curve_gcc13_O2] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`h:int16#byte list#bool`,`h:int16#byte list#bool`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:int16`; `k:byte list`; `b:bool`] THEN
  X_GEN_TAC `cc:int64` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "CC")) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `s2n_key_share_curve_step_gcc13_O2 nc cp cid csz cslot cc (g,k,b)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`nc:num`; `cp:num->int64`; `cid:num->int16`;
      `csz:num->byte`; `cslot:num->int64`; `P:int64->bool`; `cc:int64`;
      `g:int16`; `k:byte list`; `b:bool`] S2N_CHB_KS_STEP_CLOSURE) THEN
    USE_THEN "CC" (fun th -> ASM_REWRITE_TAC[th]);
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The curve chosen is a curve of the configuration whose code is    *)
(* in the client's groups.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_chb_good_curve = new_definition
 `s2n_chb_good_curve (cfg:tls_cfg) (ch:tls_client_hello) (ecnt:num)
    (ecv:num->int64) (eids:num->int16) (q:int64) <=>
    ?j. j < ecnt /\ q = ecv j /\ tls_group_legal cfg ch (eids j)`;;

let S2N_CHB_GROUP_LEGAL = prove
 (`!(cfg:tls_cfg) (ch:tls_client_hello) (gs:int16 list) (ecnt:num)
    (ecv:num->int64) (eids:num->int16) (oldc:num->int64) (csz:num->byte)
    (zs:(int16#byte list#bool)list) (cslot:num->int64)
    (sc:int64) (skg:int64) (cc:int64) (ckg:int64) (ckm:int64) (x2:int64)
    (kd:num) (p0:int64) (p1:int64) (p2:int64) (p3:int64) (d0:int16)
    (d1:int16) (d2:int16) (d3:int16) idv (cnt:byte) (gp:int64) (cid:int16)
    (config:int64) (override:int64) (cpolicy:int64) (sm:int32).
     tls_ch_groups ch = SOME gs /\
     (!j. j < ecnt ==> MEM (eids j) (tls_cfg_groups cfg) /\
                       ~(tls_group_nid (eids j) = 0)) /\
     (!j. oldc j = word 0 \/
          (j < ecnt /\ oldc j = ecv j /\ MEM (eids j) gs)) /\
     (!j. cslot j = s2n_sg_curve_slot_gcc13_O2 ecnt ecv eids gs oldc j) /\
     p0 = cslot 0 /\ p1 = cslot 1 /\ p2 = cslot 2 /\ p3 = cslot 3 /\
     (sc = word 0 \/ sc = s2n_sg_curve_choice_gcc13_O2 ecnt cslot) /\
     skg = word 0 /\ ckg = word 0 /\
     cc = s2n_key_share_curve_gcc13_O2 ecnt ecv eids csz cslot (word 0) zs /\
     x2 = s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
           (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) /\
     kd = s2n_sks_kind_gcc13_O2
           ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/
            override = word 0 /\ cpolicy = word 0)
           ckg ckm skg
           (~(gp = word 0) /\
            s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) <
            val cnt)
           cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv
                      (val cnt)) /\
     s2n_prch_sel_ok_gcc13_O2 sc skg kd sm /\
     ~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0)
     ==> ~((if kd = 1 \/ kd = 2 then word 0
            else if kd = 3 then cc else if kd = 4 then x2 else sc) =
           word 0) /\
         s2n_chb_good_curve cfg ch ecnt ecv eids
          (if kd = 1 \/ kd = 2 then word 0
           else if kd = 3 then cc else if kd = 4 then x2 else sc)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!j. ~((cslot:num->int64) j = word 0)
        ==> j < ecnt /\ cslot j = (ecv:num->int64) j /\
            s2n_chb_good_curve cfg ch ecnt ecv eids ((ecv:num->int64) j)`
  (LABEL_TAC "SL") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ecnt:num`; `ecv:num->int64`; `eids:num->int16`;
                  `gs:int16 list`; `oldc:num->int64`; `j:num`]
           S2N_CHB_SLOT_PROPS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[s2n_chb_good_curve; tls_group_legal; tls_opt_mem] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    free_in `s2n_sg_curve_slot_gcc13_O2` (concl th) &&
    free_in `cslot:num->int64` (concl th))) THEN
  SUBGOAL_THEN
   `!j. (cslot:num->int64) j = word 0 \/
        s2n_chb_good_curve cfg ch ecnt ecv eids (cslot j)`
  (LABEL_TAC "SL2") THENL
   [GEN_TAC THEN ASM_CASES_TAC `(cslot:num->int64) j = word 0` THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN USE_THEN "SL" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        lhs(concl th) = `(cslot:num->int64) j` then SUBST1_TAC th
        else failwith "") THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sc = word 0 \/ s2n_chb_good_curve cfg ch ecnt ecv eids sc`
  (LABEL_TAC "SC") THENL
   [FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
        free_in `s2n_sg_curve_choice_gcc13_O2` (concl th)
      then STRIP_ASSUME_TAC th else failwith "") THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`ecnt:num`; `cslot:num->int64`] S2N_CHB_CURVE_CHOICE) THEN
      STRIP_TAC THENL
       [ASM_MESON_TAC[];
        USE_THEN "SL2" (MP_TAC o SPEC `j:num`) THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cc = word 0 \/ s2n_chb_good_curve cfg ch ecnt ecv eids cc`
  (LABEL_TAC "CC") THENL
   [MP_TAC(SPECL [`ecnt:num`; `ecv:num->int64`; `eids:num->int16`;
      `csz:num->byte`; `cslot:num->int64`;
      `s2n_chb_good_curve cfg ch ecnt ecv eids`;
      `zs:(int16#byte list#bool)list`; `word 0:int64`]
      S2N_CHB_KS_CURVE_CLOSURE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        USE_THEN "SL" (MP_TAC o SPEC `j:num`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
        DISJ1_TAC THEN REFL_TAC];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `cc:int64`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s2n_chb_good_curve cfg ch ecnt ecv eids`; `sc:int64`;
    `skg:int64`; `cc:int64`; `ckg:int64`; `cnt:byte`; `idv:num`; `p0:int64`;
    `p1:int64`; `p2:int64`; `p3:int64`; `d0:int16`; `d1:int16`; `d2:int16`;
    `d3:int16`; `kd:num`; `x2:int64`] S2N_SKSEL_SUPPORTED_GCC13_O2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY(USE_THEN "SC" ACCEPT_TAC) THEN TRY(USE_THEN "CC" ACCEPT_TAC) THEN
    TRY(DISJ1_TAC THEN REFL_TAC) THEN
    TRY(USE_THEN "SL2" (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    TRY(USE_THEN "SL2" (MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    TRY(USE_THEN "SL2" (MP_TAC o SPEC `2`) THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    TRY(USE_THEN "SL2" (MP_TAC o SPEC `3`) THEN ASM_REWRITE_TAC[] THEN
        NO_TAC);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "SUP") THEN
  SUBGOAL_THEN `(if kd = 1 then ckg:int64
                 else if kd = 3 \/ kd = 4 then word 0 else skg:int64) =
                word 0` (LABEL_TAC "HYB") THENL
   [ASM_REWRITE_TAC[COND_ID]; ALL_TAC] THEN
  MP_TAC(SPECL [`sc:int64`; `skg:int64`; `cc:int64`; `ckg:int64`;
      `ckm:int64`; `gp:int64`; `cnt:byte`; `idv:num`; `p0:int64`;
      `p1:int64`; `p2:int64`; `p3:int64`; `d0:int16`; `d1:int16`;
      `d2:int16`; `d3:int16`; `cid:int16`; `kd:num`; `x2:int64`;
      `config:int64`; `override:int64`; `cpolicy:int64`]
      S2N_SKSEL_SELECTED_GCC13_O2) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_prch_sel_ok_gcc13_O2] o
      check (fun th -> try
        fst(dest_const(rator(rator(rator(rator(concl th)))))) =
        "s2n_prch_sel_ok_gcc13_O2" with _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_sks_selected_gcc13_O2] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  USE_THEN "HYB" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "SUP" (fun th -> MP_TAC(CONJUNCT1 th)) THEN
  SPEC_TAC(`if kd = 1 \/ kd = 2 then word 0
            else if kd = 3 then cc:int64 else if kd = 4 then x2:int64
            else sc:int64`,`c:int64`) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 3. The configuration through the pointers, and the code at the       *)
(* pointer.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_CODES_REL_EL = prove
 (`!l (arr:int64) s j. s2n_codes_rel arr l s /\ j < LENGTH l
     ==> EL j l = read (memory :> bytes16
            (read (memory :> bytes64 (word_add arr (word(8 * j)))) s)) s`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `j:num` num_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[s2n_codes_rel; EL; HD; MULT_CLAUSES; WORD_ADD_0] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[s2n_codes_rel; EL; TL; LT_SUC] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add arr (word 8):int64`;
                                  `s:armstate`; `n:num`]) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `8 + 8 * n = 8 * SUC n` (fun th -> REWRITE_TAC[th]) THEN
    ARITH_TAC]);;

let s2n_chb_curve_table = new_definition
 `s2n_chb_curve_table (eids:num->int16) (n:num) <=>
    !j. j < n ==> ~(tls_group_nid (eids j) = 0)`;;

let S2N_CHB_CFG_GROUPS = prove
 (`!(cfg:tls_cfg) (carr:int64) (ecnt:num) (ecv:num->int64) (eids:num->int16)
    (s:armstate).
     LENGTH(tls_cfg_groups cfg) = ecnt /\
     s2n_codes_rel carr (tls_cfg_groups cfg) s /\
     (!j. j < ecnt
          ==> read (memory :> bytes64(word_add carr (word(8 * j)))) s =
              ecv j /\
              read (memory :> bytes16(ecv j)) s = eids j) /\
     s2n_chb_curve_table eids ecnt
     ==> !j. j < ecnt ==> MEM (eids j) (tls_cfg_groups cfg) /\
                          ~(tls_group_nid (eids j) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j < LENGTH(tls_cfg_groups cfg)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64(word_add carr (word(8 * j)))) s =
                (ecv:num->int64) j /\
                read (memory :> bytes16((ecv:num->int64) j)) s = eids j`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `EL j (tls_cfg_groups cfg) = (eids:num->int16) j`
   (LABEL_TAC "EQ") THENL
   [MP_TAC(SPECL [`tls_cfg_groups cfg`; `carr:int64`; `s:armstate`;
                  `j:num`] S2N_CHB_CODES_REL_EL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "EQ" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC MEM_EL THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_chb_curve_table] o
      check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
        "s2n_chb_curve_table" with _ -> false)) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]]);;

let S2N_CHB_GROUP_CODE = prove
 (`!(cfg:tls_cfg) (ch:tls_client_hello) ecnt (ecv:num->int64)
    (eids:num->int16) (curve:int64) (s:armstate).
     s2n_chb_good_curve cfg ch ecnt ecv eids curve /\
     (!j. j < ecnt ==> read (memory :> bytes16(ecv j)) s = eids j)
     ==> tls_group_legal cfg ch (read (memory :> bytes16 curve) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_chb_good_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)
    (LABEL_TAC "RD")) THEN
  USE_THEN "RD" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* PART 4. The pointer in the post, and the lemma for a caller.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_SPLICE_FIELD = prove
 (`!c n k l v rest.
     (s2n_prch_splice_gcc13_O2 c 0 n (CONS (k,l,v) rest)) DIV 2 EXP (8 * k) =
     v MOD 2 EXP (8 * l) +
     2 EXP (8 * l) * s2n_prch_splice_gcc13_O2 c (k + l) n rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  REWRITE_TAC[SUB_0; MULT_CLAUSES; EXP; DIV_1] THEN
  ABBREV_TAC `X = c MOD 2 EXP (8 * k)` THEN
  ABBREV_TAC `Y = v MOD 2 EXP (8 * l) +
                  2 EXP (8 * l) *
                  s2n_prch_splice_gcc13_O2 c (k + l) n rest` THEN
  SUBGOAL_THEN `X < 2 EXP (8 * k)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X + 2 EXP (8 * k) * Y`; `2 EXP (8 * k)`; `Y:num`; `X:num`]
    DIVMOD_UNIQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; SIMP_TAC[]]);;

let S2N_CHB_WORD64_ADD_HIGH = prove
 (`!v R. word (v MOD 2 EXP 64 + 2 EXP 64 * R):int64 = word v`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN REWRITE_TAC[DIMINDEX_64] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MULT_ADD; MOD_MOD_REFL]);;

let S2N_CHB_CURVE_STORED = prove
 (`!(conn:int64) c1 c2 v1 v2 v3 (s:armstate).
     s2n_prch_pieces_gcc13_O2 conn
       (s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3])
       c2 s
     ==> read (memory :> bytes64(word_add conn (word 600))) s = word v1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_prch_pieces_gcc13_O2] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP (SPECL
    [`word_add conn (word 4):int64`; `900`;
     `s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3]`;
     `596`; `s:armstate`] S2N_CHB_READ_BYTES64)
    (CONJ th (ARITH_RULE `596 + 8 <= 900`)))) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `4 + 596 = 600`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_CHB_SPLICE_FIELD; ARITH_RULE `8 * 8 = 64`] THEN
  REWRITE_TAC[S2N_CHB_WORD64_ADD_HIGH]);;

let S2N_CHB_GROUP_CHOICE = prove
 (`!(cfg:tls_cfg) (ch:tls_client_hello) (gs:int16 list) (ecnt:num)
    (ecv:num->int64) (eids:num->int16) (oldc:num->int64) (csz:num->byte)
    (zs:(int16#byte list#bool)list) (cslot:num->int64)
    (sc:int64) (skg:int64) (cc:int64) (ckg:int64) (ckm:int64) (x2:int64)
    (kd:num) (p0:int64) (p1:int64) (p2:int64) (p3:int64) (d0:int16)
    (d1:int16) (d2:int16) (d3:int16) idv (cnt:byte) (gp:int64) (cid:int16)
    (config:int64) (override:int64) (cpolicy:int64) (sm:int32)
    (carr:int64) (conn:int64) c1 c2 v2 v3 (s:armstate).
     tls_ch_groups ch = SOME gs /\
     LENGTH(tls_cfg_groups cfg) = ecnt /\
     s2n_codes_rel carr (tls_cfg_groups cfg) s /\
     (!j. j < ecnt
          ==> read (memory :> bytes64(word_add carr (word(8 * j)))) s =
              ecv j /\
              read (memory :> bytes16(ecv j)) s = eids j) /\
     s2n_chb_curve_table eids ecnt /\
     (!j. oldc j = word 0 \/
          (j < ecnt /\ oldc j = ecv j /\ MEM (eids j) gs)) /\
     (!j. cslot j = s2n_sg_curve_slot_gcc13_O2 ecnt ecv eids gs oldc j) /\
     p0 = cslot 0 /\ p1 = cslot 1 /\ p2 = cslot 2 /\ p3 = cslot 3 /\
     (sc = word 0 \/ sc = s2n_sg_curve_choice_gcc13_O2 ecnt cslot) /\
     skg = word 0 /\ ckg = word 0 /\
     cc = s2n_key_share_curve_gcc13_O2 ecnt ecv eids csz cslot (word 0) zs /\
     x2 = s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
           (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) /\
     kd = s2n_sks_kind_gcc13_O2
           ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/
            override = word 0 /\ cpolicy = word 0)
           ckg ckm skg
           (~(gp = word 0) /\
            s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) <
            val cnt)
           cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv
                      (val cnt)) /\
     s2n_prch_sel_ok_gcc13_O2 sc skg kd sm /\
     ~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0) /\
     s2n_prch_pieces_gcc13_O2 conn
      (s2n_prch_splice_gcc13_O2 c1 0 900
        [596,8,val(if kd = 1 \/ kd = 2 then word 0
                   else if kd = 3 then cc else if kd = 4 then x2 else sc);
         660,16,v2; 748,8,v3]) c2 s
     ==> tls_group_legal cfg ch
          (read (memory :> bytes16
            (read (memory :> bytes64(word_add conn (word 600))) s)) s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `!j. j < ecnt
                    ==> read (memory :> bytes16((ecv:num->int64) j)) s =
                        (eids:num->int16) j` (LABEL_TAC "RD") THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `carr:int64`; `ecnt:num`; `ecv:num->int64`;
                `eids:num->int16`; `s:armstate`] S2N_CHB_CFG_GROUPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `ch:tls_client_hello`; `gs:int16 list`;
    `ecnt:num`; `ecv:num->int64`; `eids:num->int16`; `oldc:num->int64`;
    `csz:num->byte`; `zs:(int16#byte list#bool)list`; `cslot:num->int64`;
    `sc:int64`; `skg:int64`; `cc:int64`; `ckg:int64`; `ckm:int64`; `x2:int64`;
    `kd:num`; `p0:int64`; `p1:int64`; `p2:int64`; `p3:int64`; `d0:int16`;
    `d1:int16`; `d2:int16`; `d3:int16`; `idv:num`; `cnt:byte`; `gp:int64`;
    `cid:int16`; `config:int64`; `override:int64`; `cpolicy:int64`;
    `sm:int32`] S2N_CHB_GROUP_LEGAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CHB_CURVE_STORED o
    check (s2n_chb_is_app "s2n_prch_pieces_gcc13_O2")) THEN
  REWRITE_TAC[WORD_VAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC S2N_CHB_GROUP_CODE THEN
  EXISTS_TAC `ecnt:num` THEN EXISTS_TAC `ecv:num->int64` THEN
  EXISTS_TAC `eids:num->int16` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
