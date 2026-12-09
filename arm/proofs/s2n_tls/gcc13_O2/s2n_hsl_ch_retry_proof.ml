(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the statements of s2n_hsl_ch_retry_spec.ml: the second          *)
(* ClientHello of a retry against the first (package D3b of the lift of the  *)
(* handler).                                                                 *)
(*                                                                           *)
(* The entry of the view of a hello for an extension type is the first       *)
(* extension of that type of the list of the hello (s2n_pch_hext against     *)
(* tls_find_ext, through the injectivity of the extension identifiers on the *)
(* supported types), so that the comparison of the views                     *)
(* (s2n_pch_retry_ok_gcc13_O2) gives the equality of the data of an          *)
(* extension that is not one of the types that may change, when the data of  *)
(* the first are not empty and shorter than 2^32 bytes (the length of the    *)
(* entry is a 32-bit word). The data of the extensions of a hello decoded    *)
(* from a message are shorter than the message (S2N_CHB_HELLO_BYTES_SOME of  *)
(* the bridge); the data of the groups list are bounded by the encoding of   *)
(* the list.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_retry_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_choices_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The first extension of a type in the view of a hello.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCR_FIND_MIN = prove
 (`!t (es:tls_exts) d. tls_find_ext t es = SOME d
     ==> ?j. j < LENGTH es /\ EL j es = (t,d) /\
             !i. i < j ==> ~(FST (EL i es) = t)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[tls_find_ext; option_DISTINCT]
    THEN
  SPEC_TAC(`h:int16#byte list`,`h:int16#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int16`; `b:byte list`] THEN
  REWRITE_TAC[tls_find_ext] THEN
  ASM_CASES_TAC `a:int16 = t` THEN ASM_REWRITE_TAC[option_INJ] THENL
   [X_GEN_TAC `d:byte list` THEN DISCH_THEN SUBST_ALL_TAC THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[EL; HD; LT_0; LENGTH; LT] THEN ARITH_TAC;
    X_GEN_TAC `d:byte list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:byte list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC j` THEN
    ASM_REWRITE_TAC[EL; TL; LT_SUC; LENGTH] THEN
    X_GEN_TAC `i:num` THEN
    STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
    ASM_REWRITE_TAC[EL; HD; TL; LT_0; LT_SUC; FST] THEN DISCH_TAC THEN
    ASM_MESON_TAC[]]);;

let S2N_HCR_PEQ = prove
 (`!t (es:tls_exts) k.
     MEM t s2n_supported_extensions_gcc13_O2
     ==> ((k < LENGTH es /\
           MEM (FST (EL k es)) s2n_supported_extensions_gcc13_O2 /\
           s2n_extension_id_gcc13_O2 (FST (EL k es)) =
           s2n_extension_id_gcc13_O2 t) <=>
          (k < LENGTH es /\ FST (EL k es) = t))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_CHB_ID_INJ THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCR_HEXT_SOME = prove
 (`!t (es:tls_exts) d.
     MEM t s2n_supported_extensions_gcc13_O2 /\ tls_find_ext t es = SOME d
     ==> s2n_pch_hext (SOME es) (s2n_extension_id_gcc13_O2 t) =
         (((word(LENGTH d):int32),d),t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`; `d:byte list`] S2N_HCR_FIND_MIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[s2n_pch_hext] THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`] S2N_HCR_PEQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `?k. k < LENGTH (es:tls_exts) /\ FST (EL k es) = t`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
  SUBGOAL_THEN `(minimal k. k < LENGTH (es:tls_exts) /\ FST (EL k es) = t) = j`
   (LABEL_TAC "MINJ") THENL
   [MP_TAC(ISPEC `\k. k < LENGTH (es:tls_exts) /\ FST (EL k es) = t` MINIMAL)
     THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `?k. k < LENGTH (es:tls_exts) /\ FST (EL k es) = t`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
    STRIP_TAC THEN
    ABBREV_TAC `mm = minimal k. k < LENGTH (es:tls_exts) /\ FST (EL k es) = t`
      THEN
    MP_TAC (SPECL [`mm:num`; `j:num`] LT_CASES) THEN
    STRIP_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[FST]];
    USE_THEN "MINJ" (fun th -> REWRITE_TAC[th; LET_DEF; LET_END_DEF]) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[FST; SND]]);;

let S2N_HCR_HEXT_NONE = prove
 (`!t (es:tls_exts).
     MEM t s2n_supported_extensions_gcc13_O2 /\ tls_find_ext t es = NONE
     ==> s2n_pch_hext (SOME es) (s2n_extension_id_gcc13_O2 t) =
         (((word 0:int32),([]:byte list)),(word 0:int16))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_pch_hext] THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`] S2N_HCR_PEQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`] S2N_CHB_FIND_EXT_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(?k. k < LENGTH (es:tls_exts) /\ FST (EL k es) = t)`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[]);;

let S2N_HCR_WORD_NZ = prove
 (`!n. 0 < n /\ n < 2 EXP 32 ==> ~(word n:int32 = word 0)`,
  GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`)
    THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The data of an extension that the comparison keeps.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCR_EXT_STMT =
 `!test (v1:int16) (r1:byte list) (sid1:byte list) (cs1:int16 list)
   (m1:byte list) (e1:tls_exts option)
   (v2:int16) (r2:byte list) (sid2:byte list) (cs2:int16 list)
   (m2:byte list) (e2:tls_exts option) (t:int16) (d:byte list).
    s2n_pch_retry_ok_gcc13_O2 test
      (s2n_pch_hview (ClientHello v1 r1 sid1 cs1 m1 e1))
      (s2n_pch_hview (ClientHello v2 r2 sid2 cs2 m2 e2)) /\
    MEM t s2n_supported_extensions_gcc13_O2 /\
    ~(val t = 41) /\ ~(val t = 42) /\ ~(val t = 43) /\ ~(val t = 44) /\
    ~(val t = 51) /\
    tls_ch_ext (ClientHello v1 r1 sid1 cs1 m1 e1) t = SOME d /\
    ~(d = []) /\ LENGTH d < 2 EXP 32
    ==> tls_ch_ext (ClientHello v2 r2 sid2 cs2 m2 e2) t = SOME d`;;

let S2N_HCR_EXT = prove
 (S2N_HCR_EXT_STMT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["RETRY";"SUPP";"N41";"N42";"N43";"N44";"N51";"EXT1";"DNE";"DLT"]
           (CONJUNCTS th))) THEN
    MP_TAC(ISPEC `e1:tls_exts option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> USE_THEN "EXT1" MP_TAC THEN
        REWRITE_TAC[th; tls_ch_ext; option_DISTINCT])
      (X_CHOOSE_THEN `es1:tls_exts` (LABEL_TAC "E1"))) THEN
    USE_THEN "E1" (fun e1 -> USE_THEN "EXT1" (fun ext ->
      LABEL_TAC "FIND1" (REWRITE_RULE[e1; tls_ch_ext] ext))) THEN
    MP_TAC(SPECL [`t:int16`; `es1:tls_exts`; `d:byte list`] S2N_HCR_HEXT_SOME)
      THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "SUPP" ACCEPT_TAC; USE_THEN "FIND1" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "H1") THEN
    SUBGOAL_THEN `s2n_extension_id_gcc13_O2 t < 21` (LABEL_TAC "IDLT") THENL
     [USE_THEN "SUPP" (fun s -> ACCEPT_TAC(CONJUNCT1(MATCH_MP S2N_CHB_ID_MEM
       s)));
      ALL_TAC] THEN
    SUBGOAL_THEN `~(word (LENGTH (d:byte list)):int32 = word 0)` (LABEL_TAC
      "WNZ")
    THENL
     [MATCH_MP_TAC S2N_HCR_WORD_NZ THEN
      USE_THEN "DLT" (fun l -> USE_THEN "DNE" (fun n -> MP_TAC n THEN MP_TAC
        l)) THEN
      SPEC_TAC(`d:byte list`,`d:byte list`) THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_CONS_NIL] THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "RETRY" (fun r ->
      MP_TAC(REWRITE_RULE[s2n_pch_hview; s2n_pch_retry_ok_gcc13_O2] r)) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["LVE";"CME";"TESTI";"KALL"] (CONJUNCTS th))) THEN
    USE_THEN "KALL" (fun k -> USE_THEN "IDLT" (fun idlt -> USE_THEN "E1" (fun
      e1 ->
      USE_THEN "H1" (fun h1 ->
      LABEL_TAC "OK1" (REWRITE_RULE[idlt; e1; h1]
        (MATCH_MP (SPEC `s2n_extension_id_gcc13_O2 t` k) idlt)))))) THEN
    MP_TAC(ISPEC `e2:tls_exts option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> LABEL_TAC "E2N" th THEN
        USE_THEN "OK1" MP_TAC THEN
        (fun (asl,w) -> REWRITE_TAC(map (fun n -> assoc n asl)
           ["E2N";"WNZ";"N41";"N42";"N43";"N44";"N51";"DNE"] @
           [s2n_pch_hext; s2n_pch_entry_ok_gcc13_O2; MEM; option_DISTINCT])
           (asl,w)))
      (X_CHOOSE_THEN `es2:tls_exts` (LABEL_TAC "E2S"))) THEN
    MP_TAC(ISPEC `tls_find_ext t es2` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> LABEL_TAC "F2N" th THEN
        MP_TAC(SPECL [`t:int16`; `es2:tls_exts`] S2N_HCR_HEXT_NONE) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [USE_THEN "SUPP" ACCEPT_TAC; USE_THEN "F2N"
           ACCEPT_TAC];
          ALL_TAC] THEN
        DISCH_THEN(LABEL_TAC "HN") THEN
        USE_THEN "OK1" MP_TAC THEN
        (fun (asl,w) -> REWRITE_TAC(map (fun n -> assoc n asl)
           ["E2S";"HN";"WNZ";"N41";"N42";"N43";"N44";"N51";"DNE"] @
           [s2n_pch_entry_ok_gcc13_O2; MEM; option_DISTINCT]) (asl,w)))
      (X_CHOOSE_THEN `d2:byte list` (LABEL_TAC "F2S"))) THEN
    MP_TAC(SPECL [`t:int16`; `es2:tls_exts`; `d2:byte list`] S2N_HCR_HEXT_SOME)
      THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "SUPP" ACCEPT_TAC; USE_THEN "F2S" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "HS") THEN
    USE_THEN "OK1" MP_TAC THEN
    (fun (asl,w) -> REWRITE_TAC(map (fun n -> assoc n asl)
       ["E2S";"HS";"WNZ";"N41";"N42";"N43";"N44";"N51"] @
       [s2n_pch_entry_ok_gcc13_O2; MEM]) (asl,w)) THEN
    DISCH_THEN(fun th -> USE_THEN "E2S" (fun e2 -> USE_THEN "F2S" (fun f2 ->
      REWRITE_TAC[e2; tls_ch_ext; f2; option_INJ; CONJUNCT2 th]))));;

(* ------------------------------------------------------------------------- *)
(* The groups and the data of the extensions of a decoded hello.             *)
(* ------------------------------------------------------------------------- *)

let S2N_HCR_GROUPS_NE = prove
 (`!(ch:tls_client_hello) gs. tls_ch_groups ch = SOME gs
     ==> ?d. tls_ch_ext ch tls_ext_supported_groups = SOME d /\
             ~(d = []) /\ LENGTH d < 2 EXP 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ch_groups] THEN
  MP_TAC(ISPEC `tls_ch_ext ch tls_ext_supported_groups` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_opt_decode; option_DISTINCT] THEN
  REWRITE_TAC[TLS_DECODE_EQ_SOME] THEN DISCH_TAC THEN
  EXISTS_TAC `a:byte list` THEN
  MP_TAC(SPECL [`a:byte list`; `gs:int16 list`; `[]:byte list`]
    (REWRITE_RULE[tls_decodes] TLS_DECODES_GET_NAMED_GROUP_LIST)) THEN
  ASM_REWRITE_TAC[tls_named_group_list_wf; tls_bounded] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
  FIRST_X_ASSUM(fun th -> if (try lhs(concl th) = `a:byte list` with _ ->
    false)
    then SUBST_ALL_TAC(REWRITE_RULE[APPEND_NIL] th) else failwith "no") THEN
  SUBGOAL_THEN `LENGTH(tls_named_group_list gs) = 2 + LENGTH(tls_list tls_u16
    gs)`
    ASSUME_TAC THENL
   [REWRITE_TAC[tls_named_group_list; tls_vector; LENGTH_APPEND;
     LENGTH_TLS_UINT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `tls_named_group_list gs = []` THEN
    DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
    REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC]);;

let S2N_HCR_FIND_LEN = prove
 (`!t (es:tls_exts) d. tls_find_ext t es = SOME d
     ==> LENGTH d + 4 <= LENGTH (tls_list tls_extension es)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[tls_find_ext; option_DISTINCT]
    THEN
  SPEC_TAC(`h:int16#byte list`,`h:int16#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int16`; `b:byte list`] THEN
  REWRITE_TAC[tls_find_ext; TLS_LIST_CLAUSES; LENGTH_APPEND; tls_extension;
              tls_vector; LENGTH_TLS_UINT; LENGTH_TLS_U16] THEN
  ASM_CASES_TAC `a:int16 = t` THEN ASM_REWRITE_TAC[option_INJ] THENL
   [X_GEN_TAC `d:byte list` THEN DISCH_THEN SUBST_ALL_TAC THEN ARITH_TAC;
    X_GEN_TAC `d:byte list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:byte list`) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC]);;

let S2N_HCR_EXT_LEN = prove
 (`!l v r sid cs m es rest t d.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello v r sid cs m (SOME es),rest) /\
     tls_find_ext t es = SOME d
     ==> LENGTH d < LENGTH l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `v:int16`; `r:byte list`; `sid:byte list`;
    `cs:int16 list`; `m:byte list`; `es:tls_exts`; `rest:byte list`]
    S2N_CHB_HELLO_BYTES_SOME) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`; `d:byte list`] S2N_HCR_FIND_LEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:byte list->num` o
    check (fun th -> try lhs(concl th) = `l:byte list` with _ -> false)) THEN
  REWRITE_TAC[LENGTH_APPEND; tls_extensions; tls_vector; LENGTH_TLS_UINT;
              LENGTH_TLS_U16] THEN
  ASM_ARITH_TAC);;

let S2N_HCR_SIDE = prove
 (`!(t:int16). (t = word 10 \/ t = word 0)
    ==> MEM t s2n_supported_extensions_gcc13_O2 /\
        ~(val t = 41) /\ ~(val t = 42) /\ ~(val t = 43) /\ ~(val t = 44) /\
        ~(val t = 51)`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM; VAL_WORD; DIMINDEX_16]
    THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The groups of the two hellos (S2N_HCR_GROUPS1, S2N_HCR_GROUPS).           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCR_GROUPS1 = prove
 (S2N_HCR_GROUPS1_STMT,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[S2N_CHB_REPAIR_ACCESSORS] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["RETRY";"G1"] (CONJUNCTS th))) THEN
    USE_THEN "G1" (fun g1 -> MP_TAC(MATCH_MP S2N_HCR_GROUPS_NE g1)) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:byte list`
      (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
        (zip ["EXT1";"DNE";"DLT"] (CONJUNCTS th)))) THEN
    SUBGOAL_THEN `MEM tls_ext_supported_groups
      s2n_supported_extensions_gcc13_O2 /\
                  ~(val tls_ext_supported_groups = 41) /\
                  ~(val tls_ext_supported_groups = 42) /\
                  ~(val tls_ext_supported_groups = 43) /\
                  ~(val tls_ext_supported_groups = 44) /\
                  ~(val tls_ext_supported_groups = 51)` (LABEL_TAC "SIDE")
                    THENL
     [MP_TAC(SPEC `tls_ext_supported_groups` S2N_HCR_SIDE) THEN
      ANTS_TAC THENL [REWRITE_TAC[tls_ext_supported_groups]; DISCH_THEN
        ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`test:bool`; `v1:int16`; `r1:byte list`; `sid1:byte list`;
      `cs1:int16 list`; `m1:byte list`; `e1:tls_exts option`; `v2:int16`;
      `r2:byte list`; `sid2:byte list`; `cs2:int16 list`; `m2:byte list`;
      `e2:tls_exts option`; `tls_ext_supported_groups`; `d:byte list`]
      S2N_HCR_EXT) THEN
    ANTS_TAC THENL
     [USE_THEN "SIDE" (fun s -> MAP_EVERY ASSUME_TAC (CONJUNCTS s)) THEN
      REPEAT CONJ_TAC THEN
      FIRST [USE_THEN "RETRY" ACCEPT_TAC; USE_THEN "EXT1" ACCEPT_TAC;
             USE_THEN "DNE" ACCEPT_TAC; USE_THEN "DLT" ACCEPT_TAC;
             FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "EXT2") THEN
    USE_THEN "G1" (fun g1 ->
      USE_THEN "EXT1" (fun x1 -> USE_THEN "EXT2" (fun x2 ->
        REWRITE_TAC[tls_ch_groups; x2; tls_opt_decode] THEN
        ACCEPT_TAC(REWRITE_RULE[tls_ch_groups; x1; tls_opt_decode] g1)))));;

let S2N_HCR_GROUPS = prove
 (S2N_HCR_GROUPS_STMT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["RETRY";"G1";"G2"] (CONJUNCTS th))) THEN
    MP_TAC(ISPECL [`test:bool`; `v1:int16`; `r1:byte list`; `sid1:byte list`;
      `cs1:int16 list`; `m1:byte list`; `e1:tls_exts option`; `v2:int16`;
      `r2:byte list`; `sid2:byte list`; `cs2:int16 list`; `m2:byte list`;
      `e2:tls_exts option`; `gs1:int16 list`] S2N_HCR_GROUPS1) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "RETRY" ACCEPT_TAC; USE_THEN "G1" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(fun g12 -> USE_THEN "G2" (fun g2 ->
      MP_TAC(TRANS (SYM g12) g2))) THEN
    REWRITE_TAC[option_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The server name of the two hellos (S2N_HCR_NAME).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCR_NAME = prove
 (S2N_HCR_NAME_STMT,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[S2N_CHB_REPAIR_ACCESSORS] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["DEC";"BLT";"RETRY";"EXT1";"DNE"] (CONJUNCTS th))) THEN
    MP_TAC(ISPEC `e1:tls_exts option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> USE_THEN "EXT1" MP_TAC THEN
        REWRITE_TAC[th; tls_ch_ext; option_DISTINCT])
      (X_CHOOSE_THEN `es1:tls_exts` (LABEL_TAC "E1"))) THEN
    USE_THEN "E1" (fun e1 -> USE_THEN "EXT1" (fun ext ->
      LABEL_TAC "FIND1" (REWRITE_RULE[e1; tls_ch_ext] ext))) THEN
    SUBGOAL_THEN `LENGTH (d:byte list) < 2 EXP 32` (LABEL_TAC "DLT") THENL
     [MP_TAC(SPECL [`body1:byte list`; `v1:int16`; `r1:byte list`;
        `sid1:byte list`; `cs1:int16 list`; `m1:byte list`; `es1:tls_exts`;
        `rest1:byte list`; `tls_ext_server_name`; `d:byte list`]
        S2N_HCR_EXT_LEN) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "DEC" (fun dec -> USE_THEN "E1" (fun e1 ->
            ACCEPT_TAC(REWRITE_RULE[e1] dec)));
          USE_THEN "FIND1" ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "BLT" (fun b -> DISCH_TAC THEN
        MP_TAC b THEN POP_ASSUM MP_TAC THEN ARITH_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN `MEM tls_ext_server_name s2n_supported_extensions_gcc13_O2 /\
                  ~(val tls_ext_server_name = 41) /\
                  ~(val tls_ext_server_name = 42) /\
                  ~(val tls_ext_server_name = 43) /\
                  ~(val tls_ext_server_name = 44) /\
                  ~(val tls_ext_server_name = 51)` (LABEL_TAC "SIDE") THENL
     [MP_TAC(SPEC `tls_ext_server_name` S2N_HCR_SIDE) THEN
      ANTS_TAC THENL [REWRITE_TAC[tls_ext_server_name]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`test:bool`; `v1:int16`; `r1:byte list`; `sid1:byte list`;
      `cs1:int16 list`; `m1:byte list`; `e1:tls_exts option`; `v2:int16`;
      `r2:byte list`; `sid2:byte list`; `cs2:int16 list`; `m2:byte list`;
      `e2:tls_exts option`; `tls_ext_server_name`; `d:byte list`]
      S2N_HCR_EXT) THEN
    ANTS_TAC THENL
     [USE_THEN "SIDE" (fun s -> MAP_EVERY ASSUME_TAC (CONJUNCTS s)) THEN
      REPEAT CONJ_TAC THEN
      FIRST [USE_THEN "RETRY" ACCEPT_TAC; USE_THEN "EXT1" ACCEPT_TAC;
             USE_THEN "DNE" ACCEPT_TAC; USE_THEN "DLT" ACCEPT_TAC;
             FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The curves recorded at the entry (S2N_HCR_OLDC).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HCR_OLDC = prove
 (S2N_HCR_OLDC_STMT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["FRESH";"SHAPE";"GEQ";"OLDLT";"OLDGE";"CF1";"CF2";"CF3";"CPOL";
            "CF4";"ECNZ";"CF5";"CF6";"ECV"] (CONJUNCTS th))) THEN
    SUBGOAL_THEN `s2n_pol_curve_list conn s0 =
                  s2n_pol_arr ecurves (val (ecnt:byte)) s0`
      (LABEL_TAC "PCL") THENL
     [MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `config:int64`;
        `override:int64`; `cpolicy:int64`; `pol:int64`; `eccp:int64`;
        `ecnt:byte`; `ecurves:int64`] S2N_HCC_POL_CURVE_LIST) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        FIRST (map (fun n -> USE_THEN n ACCEPT_TAC)
          ["CF1";"CF2";"CF3";"CPOL";"CF4";"ECNZ";"CF5";"CF6"]);
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (s2n_pol_curve_list conn s0) = val (ecnt:byte)`
      (LABEL_TAC "LEN") THENL
     [USE_THEN "PCL" (fun p -> REWRITE_TAC[p; S2N_HCC_POL_ARR_LENGTH]);
       ALL_TAC] THEN
    SUBGOAL_THEN `!j. j < val (ecnt:byte)
        ==> EL j (s2n_pol_curve_list conn s0) = (ecv:num->int64) j /\
            read (memory :> bytes16 (ecv j)) s0 = (eids:num->int16) j`
      (LABEL_TAC "CURV") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "ECV" (fun ev -> USE_THEN "PCL" (fun p ->
        MP_TAC(MP (SPEC `j:num` ev) (ASSUME `j < val (ecnt:byte)`)) THEN
        MP_TAC(SPECL [`val (ecnt:byte)`; `ecurves:int64`; `s0:armstate`;
          `j:num`]
          S2N_HCC_POL_ARR_EL) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[p] THEN
        DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]));
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `4 <= j` THENL
     [DISJ1_TAC THEN USE_THEN "OLDGE" (fun t -> ACCEPT_TAC(MP (SPEC `j:num` t)
       (ASSUME `4 <= j`)));
      ALL_TAC] THEN
    SUBGOAL_THEN `j < 4` (LABEL_TAC "J4") THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "OLDLT" (fun t -> USE_THEN "J4" (fun j4 ->
      LABEL_TAC "OJ" (MP (SPEC `j:num` t) j4))) THEN
    USE_THEN "FRESH" (fun f -> MP_TAC(REWRITE_RULE[s2n_int_fresh; LET_DEF;
      LET_END_DEF] f)) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN(fun th -> let cs = CONJUNCTS th in
      let hc c t = can (find_term (fun u -> is_const u && fst(dest_const u) =
        c)) (concl t) in
      LABEL_TAC "FCM" (find (hc "s2n_pol_curve_list") cs) THEN
      LABEL_TAC "FC0" (hd cs)) THEN
    USE_THEN "SHAPE" (fun s -> MP_TAC(REWRITE_RULE[S2N_HCP_MS_SHAPE] s)) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> LABEL_TAC "MS0" th THEN
    DISJ1_TAC THEN
    USE_THEN "OJ" (fun oj -> REWRITE_TAC[oj]) THEN
    USE_THEN "FC0" (fun f0 -> USE_THEN "MS0" (fun ms0 ->
      MP_TAC(REWRITE_RULE[ms0; FILTER; ALL] f0))) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    MP_TAC(ARITH_RULE `j < 4 ==> j = 0 \/ j = 1 \/ j = 2 \/ j = 3`) THEN
    USE_THEN "J4" (fun j4 -> DISCH_THEN(fun th -> MP_TAC(MP th j4))) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[])
      (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
        (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
          (zip ["MS2";"CNE";"CHD";"HNE";"HRR1"] (CONJUNCTS th)))))) THEN
    SUBGOAL_THEN `HD h = tls_msg_server_hello` (LABEL_TAC "HHD") THENL
     [USE_THEN "HRR1" (fun h -> ACCEPT_TAC(CONJUNCT2(MATCH_MP TLS_HRR_HD h)));
      ALL_TAC] THEN
    SUBGOAL_THEN `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms =
      [c]`
      (LABEL_TAC "CHS") THENL
     [USE_THEN "MS2" (fun ms2 -> USE_THEN "CNE" (fun cne -> USE_THEN "CHD" (fun
       chd ->
        USE_THEN "HNE" (fun hne -> USE_THEN "HHD" (fun hhd ->
        REWRITE_TAC[ms2; FILTER; cne; chd; hne; hhd; tls_msg_client_hello;
                    tls_msg_server_hello]))))) THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "FCM" (fun fm -> USE_THEN "CHS" (fun chs ->
      MP_TAC(REWRITE_RULE[chs; LAST; NOT_CONS_NIL; GSYM ALL_MEM] fm))) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL
     [MP_TAC(ARITH_RULE `j < 4 ==> j = 0 \/ j = 1 \/ j = 2 \/ j = 3`) THEN
      USE_THEN "J4" (fun j4 -> DISCH_THEN(fun th -> MP_TAC(MP th j4))) THEN
      REWRITE_TAC[MEM] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN(LABEL_TAC "FJ") THEN
    USE_THEN "FJ" (DISJ_CASES_THEN2
      (fun a -> DISJ1_TAC THEN USE_THEN "OJ" (fun oj -> REWRITE_TAC[oj; a]))
      (fun b -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
         (zip ["FJ1";"FJ2";"FJ3"] (CONJUNCTS b)))) THEN
    DISJ2_TAC THEN
    SUBGOAL_THEN `j < val (ecnt:byte)` (LABEL_TAC "JLT") THENL
     [USE_THEN "FJ1" (fun f -> USE_THEN "LEN" (fun l ->
       ACCEPT_TAC(REWRITE_RULE[l] f)));
      ALL_TAC] THEN
    USE_THEN "CURV" (fun cv -> USE_THEN "JLT" (fun jl ->
      MP_TAC(MP (SPEC `j:num` cv) jl))) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["CJ1";"CJ2"] (CONJUNCTS th))) THEN
    SUBGOAL_THEN `oldc j = (ecv:num->int64) j` (LABEL_TAC "OCJ") THENL
     [USE_THEN "OJ" (fun oj -> USE_THEN "FJ2" (fun f2 -> USE_THEN "CJ1" (fun c1
       ->
        ACCEPT_TAC(TRANS oj (TRANS f2 c1)))));
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "JLT" ACCEPT_TAC; USE_THEN "OCJ" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `tls_msg_ch c` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> USE_THEN "FJ3" MP_TAC THEN REWRITE_TAC[th; tls_opt_all])
      (X_CHOOSE_THEN `ch1:tls_client_hello` (LABEL_TAC "MC"))) THEN
    MP_TAC(ISPEC `tls_ch_groups ch1` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> USE_THEN "FJ3" (fun f3 -> USE_THEN "MC" (fun mc ->
         MP_TAC(REWRITE_RULE[mc; th; tls_opt_all] f3) THEN REWRITE_TAC[])))
      (X_CHOOSE_THEN `gs1:int16 list` (LABEL_TAC "MG"))) THEN
    USE_THEN "FJ3" (fun f3 -> USE_THEN "MC" (fun mc -> USE_THEN "MG" (fun mg ->
      USE_THEN "FJ2" (fun f2 -> USE_THEN "CJ1" (fun c1 -> USE_THEN "CJ2" (fun
        c2 ->
        LABEL_TAC "MEMX" (REWRITE_RULE[mc; mg; tls_opt_all; f2; c1; c2]
          f3))))))) THEN
    USE_THEN "GEQ" (fun geq -> USE_THEN "MC" (fun mc -> USE_THEN "MG" (fun mg
      ->
      USE_THEN "MS2" (fun ms2 -> USE_THEN "CNE" (fun cne -> USE_THEN "CHD" (fun
        chd ->
      USE_THEN "MEMX" (fun memx ->
        MP_TAC(SPECL [`c:byte list`; `ch1:tls_client_hello`; `gs1:int16 list`]
          geq) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[ms2; MEM; cne; chd; mc; mg]; ALL_TAC] THEN
        DISCH_THEN(fun e -> ACCEPT_TAC(REWRITE_RULE[e] memx))))))))));;
