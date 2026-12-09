(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_KT_INST_KT of s2n_chv2_kt_inst_spec.ml: the eight leaves of  *)
(* the K/T block of the statements of the chain (the bytes that the loop     *)
(* over the extensions keeps, the decoder of the digest states, the bounds   *)
(* of the signature schemes, the NUL bytes of the server name and of the     *)
(* application protocol, the protocol version 34 and the curves that are     *)
(* NULL or curves of the preferences), at the instance.                      *)
(*                                                                           *)
(* THE PROOF. The leaves have no H_OLDC antecedent, so they come from the    *)
(* K/T lemmas for the WEAK form of the curves recorded at the entry          *)
(* (s2n_chv2_kw_spec.ml, s2n_chv2_kw_proof.ml). The weak hypotheses at the   *)
(* instance (S2N_KT_INST_KWHYP) are proved from the invariant as the         *)
(* hypotheses of s2n_chv2_kt_inst_proof.ml, with one more step: the curves   *)
(* recorded at the entry are NULL or curves of the policy: for the first     *)
(* hello they are NULL (s2n_int_fresh), for the second (after the            *)
(* HelloRetryRequest) the invariant says that slot j is NULL or the curve j  *)
(* of the policy; the list of the curves of the policy is that of the        *)
(* ghosts ecnt and ecv. Each leaf is then a conjunct of the lemma            *)
(* S2N_KW_PURE.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kw_proof.ml";;


(* ------------------------------------------------------------------------- *)
(* The entry lemmas for the weak form of the curves (copies of the           *)
(* lemmas of s2n_chv2_kt_inst_proof.ml with S2N_KW_ENTRY).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_ENTRY_SAME = prove
 (`!c c' nc cp cid gs.
     S2N_KT_SAME [(128,34);(1896,4);(2752,840);(162,2);(600,8)] c c' /\
     S2N_KW_ENTRY c nc cp cid gs
     ==> S2N_KW_ENTRY c' nc cp cid gs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "same") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p l. p + l <= 4280 /\
          S2N_KT_DISJ (p,l) [(128,34);(1896,4);(2752,840);(162,2);(600,8)]
          ==> s2n_elp_bytes_gcc13_O2 c' p l = s2n_elp_bytes_gcc13_O2 c p l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_SAME_BYTES THEN
    EXISTS_TAC `[(128,34);(1896,4);(2752,840);(162,2);(600,8)]` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < 4 ==> s2n_elp_bytes_gcc13_O2 c' (616 + 8 * k) 8 =
                  s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[S2N_KT_DISJ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_elp_bytes_gcc13_O2 c' 83 3 = s2n_elp_bytes_gcc13_O2 c 83 3 /\
    s2n_elp_bytes_gcc13_O2 c' 1412 1 = s2n_elp_bytes_gcc13_O2 c 1412 1 /\
    s2n_elp_bytes_gcc13_O2 c' 2383 1 = s2n_elp_bytes_gcc13_O2 c 2383 1 /\
    s2n_elp_bytes_gcc13_O2 c' 2384 256 = s2n_elp_bytes_gcc13_O2 c 2384 256 /\
    s2n_elp_bytes_gcc13_O2 c' 648 8 = s2n_elp_bytes_gcc13_O2 c 648 8 /\
    s2n_elp_bytes_gcc13_O2 c' 656 8 = s2n_elp_bytes_gcc13_O2 c 656 8 /\
    s2n_elp_bytes_gcc13_O2 c' 664 8 = s2n_elp_bytes_gcc13_O2 c 664 8 /\
    s2n_elp_bytes_gcc13_O2 c' 672 8 = s2n_elp_bytes_gcc13_O2 c 672 8 /\
    s2n_elp_bytes_gcc13_O2 c' 752 8 = s2n_elp_bytes_gcc13_O2 c 752 8 /\
    s2n_elp_bytes_gcc13_O2 c' 768 8 = s2n_elp_bytes_gcc13_O2 c 768 8 /\
    s2n_elp_bytes_gcc13_O2 c' 776 8 = s2n_elp_bytes_gcc13_O2 c 776 8 /\
    s2n_elp_bytes_gcc13_O2 c' 856 8 = s2n_elp_bytes_gcc13_O2 c 856 8 /\
    s2n_elp_bytes_gcc13_O2 c' 4120 4 = s2n_elp_bytes_gcc13_O2 c 4120 4`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[S2N_KT_DISJ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  UNDISCH_TAC `S2N_KW_ENTRY c nc cp cid gs` THEN
  REWRITE_TAC[S2N_KW_ENTRY; S2N_KW_CURS; S2N_KT_KEMZ] THEN
  ASM_SIMP_TAC[]);;

let S2N_KW_HYP_PURE2 = prove
 (`!pc s n arr (tys:num->int64) (iana:num->int16) (resp:num->byte)
   (minv:num->int16) (d:num->byte list) (c0e:num) (c0:num) (cci:num) (ccx:num)
   (md:int64) (l:byte list) (wc:int32) (fl8:byte)
   hv hr hsid hcs hcm hes hrest (ecnt:byte) (ecv:num->int64) (eids:num->int16)
   (b:bool) v1 v2 (nn:num).
   S2N_KT_STATIC_CH pc s /\ S2N_KT_LIST_RELOC pc s /\
   read (memory :> bytes64(word(pc + data_extension_lists))) s = arr /\
   read (memory :> bytes8(word(pc + 1048896))) s = word n /\ n < 256 /\
   (!j. j < n
        ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s = tys j /\
            read (memory :> bytes16(tys j)) s = iana j /\
            read (memory :> bytes8(word_add (tys j) (word 2))) s = resp j /\
            read (memory :> bytes16(word_add (tys j) (word 4))) s = minv j) /\
   LENGTH l = nn /\
   val md + nn < 2 EXP 64 /\
   s2n_get_client_hello_gcc13_O2 l =
   SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
   (!j. j < n ==> d j = S2N_CHV2_EXTD hes (iana j)) /\
   (?es. hes = SOME es /\ ~(tls_find_ext (word 43) es = NONE) /\
         tls_find_ext (word 42) es = NONE) /\
   S2N_KW_ENTRY c0e (val ecnt) ecv eids (S2N_KT_GROUPS (d 1)) /\
   S2N_CHV2_PARSED c0e c0 md nn wc fl8
    (ClientHello hv hr hsid hcs hcm hes) /\
   cci = (if b then c0
          else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v1]) /\
   ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v2]
   ==> S2N_KW_HYP n iana resp minv d (s2n_elp_bytes_gcc13_O2 ccx 2808 704) ccx
        (val ecnt) ecv eids`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `nn:num`)) THEN
    SUBGOAL_THEN `S2N_KT_STATIC n iana resp minv` ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL S2N_KT_STATIC_DERIVE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `hes:tls_exts option`)) THEN
    SUBGOAL_THEN
     `LENGTH(l:byte list) =
      (40 + LENGTH(hsid:byte list) + 2 * LENGTH(hcs:int16 list) +
       LENGTH(hcm:byte list)) +
      LENGTH(tls_list tls_extension (es:tls_exts)) + LENGTH(hrest:byte list)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`;
                          `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                          `es:tls_exts`; `hrest:byte list`] S2N_KT_HELLO_LEN)
                            THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `S2N_CHV2_PEL (c0:num) 2808
        (word_add (md:int64) (word(40 + LENGTH(hsid:byte list) +
           2 * LENGTH(hcs:int16 list) + LENGTH(hcm:byte list)))) (es:tls_exts)
             /\
      ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                   s2n_elp_bytes_gcc13_O2 (c0e:num) k l) S2N_CHV2_PARSE_KEEP`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
         is_const t && fst(dest_const t) = "S2N_CHV2_PARSED")) (concl th)))
           THEN
      REWRITE_TAC[S2N_CHV2_PARSED; S2N_CHV2_FIELDS] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      REWRITE_TAC[injectivity "option"; distinctness "option"] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `es:tls_exts`) THEN REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `S2N_KT_SAME [(128,34);(1896,4);(2752,840)] c0e c0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KT_PARSE_SAME THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `S2N_KT_SAME [(162,2);(600,8)] c0 ccx` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`c0:num`; `cci:num`; `ccx:num`; `b:bool`; `v1:num`;
                          `v2:num`] S2N_KT_CCX_SAME) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `S2N_KT_SAME [(128,34);(1896,4);(2752,840);(162,2);(600,8)] c0e ccx`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`[(128,34);(1896,4);(2752,840)]`; `[(162,2);(600,8)]`;
                    `c0e:num`; `c0:num`; `ccx:num`] S2N_KT_SAME_APPEND) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[APPEND]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `n = 20 /\ (!j. j < 20 ==> (iana:num->int16) j = S2N_KT_IANA j)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `S2N_KT_STATIC n iana resp minv` THEN
      REWRITE_TAC[S2N_KT_STATIC] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < 20 ==> (d:num->byte list) j =
                     S2N_CHV2_EXTD (SOME(es:tls_exts)) (S2N_KT_IANA j)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`d:num->byte list`; `iana:num->int16`; `n:num`;
                          `es:tls_exts`] S2N_KT_EXTD_IANA) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `S2N_KT_TABLE d (s2n_elp_bytes_gcc13_O2 ccx 2808 704)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`c0:num`; `ccx:num`; `es:tls_exts`; `md:int64`;
        `40 + LENGTH(hsid:byte list) + 2 * LENGTH(hcs:int16 list) +
         LENGTH(hcm:byte list)`; `d:num->byte list`] S2N_KT_TABLE_DERIVE) THEN
      REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      UNDISCH_TAC `val(md:int64) + LENGTH(l:byte list) < 2 EXP 64` THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) &&
          lhs(concl th) = `LENGTH(l:byte list)` then SUBST1_TAC th
          else NO_TAC) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `S2N_KW_ENTRY ccx (val(ecnt:byte)) ecv eids (S2N_KT_GROUPS (d 1))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`c0e:num`; `ccx:num`; `val(ecnt:byte)`;
                    `ecv:num->int64`; `eids:num->int16`;
                    `S2N_KT_GROUPS ((d:num->byte list) 1)`] S2N_KW_ENTRY_SAME)
                      THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[S2N_KW_HYP] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_KW_ENTRY_FROM = prove
 (`!(conn:int64) (s:armstate) (c0e:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (gs:int16 list) (c:bool).
   read (memory :> bytes(conn,4280)) s = c0e /\
   nc <= 4 /\
   read (memory :> bytes(word_add conn (word 83),3)) s = 0 /\
   s2n_elp_bytes_gcc13_O2 c0e 1412 1 <= 128 /\
   s2n_elp_bytes_gcc13_O2 c0e 2383 1 = 0 /\
   MEM (word 0:byte)
       (read (memory :> bytelist(word_add conn (word 2384),256)) s) /\
   S2N_KW_CURS nc cp cid gs c0e /\
   read (memory :> bytes64(word_add conn (word 648))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 656))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 664))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 672))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 752))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 768))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 776))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 856))) s = word 0 /\
   val(read (memory :> bytes32(word_add conn (word 4120))) s) =
   (if c then 0 else 2)
   ==> S2N_KW_ENTRY c0e nc cp cid gs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KW_ENTRY; S2N_KT_KEMZ] THEN
  SUBGOAL_THEN
   `!k. k + 8 <= 4280
        ==> read (memory :> bytes64(word_add conn (word k))) s =
            word(s2n_elp_bytes_gcc13_O2 c0e k 8)`
  (LABEL_TAC "r64") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `k:num`; `s:armstate`]
      S2N_KT_READ64E) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k + 8 <= 4280 /\
        read (memory :> bytes64(word_add conn (word k))) s = word 0
        ==> s2n_elp_bytes_gcc13_O2 c0e k 8 = 0`
  (LABEL_TAC "z64") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_WORD0 THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`c0e:num`; `k:num`; `8`] S2N_KT_BYTES_BOUND) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      USE_THEN "r64" (MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `83`; `3`; `s:armstate`]
      S2N_KT_BYTES_SUB2) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `2384`; `s:armstate`]
      S2N_KT_MEM_NUL) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]];
    FIRST_ASSUM ACCEPT_TAC;
    s2n_kt_ef_w8 `648`; s2n_kt_ef_w8 `656`;
    s2n_kt_ef_k8 `664`; s2n_kt_ef_k8 `672`; s2n_kt_ef_k8 `752`;
    s2n_kt_ef_k8 `768`; s2n_kt_ef_k8 `776`; s2n_kt_ef_k8 `856`;
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `4120`; `s:armstate`]
      S2N_KT_VAL32) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_CASES_TAC `c:bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The curves recorded at the entry of the first and of the second           *)
(* hello, from the invariant.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_POL_ARR = prove
 (`!n (a:int64) (s:armstate).
     LENGTH (s2n_pol_arr a n s) = n /\
     (!j. j < n
          ==> EL j (s2n_pol_arr a n s) =
              read (memory :> bytes64(word_add a (word(8 * j)))) s)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[s2n_pol_arr; LENGTH; LT];
    X_GEN_TAC `a:int64` THEN X_GEN_TAC `s:armstate` THEN
    REWRITE_TAC[s2n_pol_arr; LENGTH] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add (a:int64) (word 8)`; `s:armstate`])
    THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN
    STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THENL
     [DISCH_TAC THEN REWRITE_TAC[EL; HD; MULT_CLAUSES; WORD_ADD_0];
      DISCH_TAC THEN REWRITE_TAC[EL; TL] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n':num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[ARITH_RULE `8 * SUC n = 8 + 8 * n`] THEN
      CONV_TAC WORD_RULE]]);;

let S2N_KW_CURS_FROM = prove
 (`!(conn:int64) (s:armstate) (c0e:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (gs:int16 list).
     read (memory :> bytes(conn,4280)) s = c0e /\
     (!k. k < 4
          ==> read (memory :> bytes64(word_add conn (word(616 + 8 * k)))) s =
              word 0 \/
              (k < nc /\
               read (memory :> bytes64(word_add conn (word(616 + 8 * k)))) s =
               cp k))
     ==> S2N_KW_CURS nc cp cid gs c0e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_KW_CURS] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `616 + 8 * k`;
                `s:armstate`] S2N_KT_READ64E) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(616 + 8 * k) + 8 <= 4280` (fun th -> ALL_TAC) THENL
   [ALL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_ALL4 = prove
 (`!P:num->bool. ALL P [0;1;2;3] <=> (!k. k < 4 ==> P k)`,
  GEN_TAC THEN REWRITE_TAC[ALL] THEN EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC]);;

let S2N_KT_POL_CURVE_LIST = prove
 (`!(conn:int64) (s:armstate) (override:int64) (cpolicy:int64) (config:int64)
    (eccp:int64) (ecnt:byte) (ecurves:int64) (ecv:num->int64)
    (eids:num->int16).
     read (memory :> bytes64(word_add conn (word 16))) s = override /\
     read (memory :> bytes64(word_add conn (word 8))) s = config /\
     read (memory :> bytes64(word_add config (word 96))) s = cpolicy /\
     read (memory :> bytes64(word_add (if override = word 0 then cpolicy
                                       else override) (word 40))) s = eccp /\
     ~(eccp = word 0) /\
     (read (memory :> bytes8 eccp) s = ecnt /\
      read (memory :> bytes64(word_add eccp (word 8))) s = ecurves /\
      (!i. i < val ecnt
           ==> read (memory :> bytes64(word_add ecurves (word(8 * i)))) s =
               ecv i /\
               read (memory :> bytes16(ecv i)) s = eids i))
     ==> LENGTH(s2n_pol_curve_list conn s) = val ecnt /\
         (!j. j < val ecnt ==> EL j (s2n_pol_curve_list conn s) = ecv j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s2n_pol_curve_list conn s = s2n_pol_arr ecurves (val(ecnt:byte)) s`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_curve_list; s2n_pol_ep; s2n_policy_of; LET_DEF;
                LET_END_DEF] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`val(ecnt:byte)`; `ecurves:int64`; `s:armstate`]
    S2N_KT_POL_ARR) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
    is_forall(concl th) && can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "EL")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
    is_forall(concl th) && free_in `eids:num->int16` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_KT_RETRY_SLOTS = prove
 (`!(slot:num->int64) (L:int64 list) (nc:num) (cp:num->int64)
    (X:num->bool).
     LENGTH L = nc /\ (!j. j < nc ==> EL j L = cp j) /\
     (!k. k < 4 ==> slot k = word 0 \/
                    (k < LENGTH L /\ slot k = EL k L /\ X k))
     ==> !k. k < 4 ==> slot k = word 0 \/ (k < nc /\ slot k = cp k)`,
  MESON_TAC[]);;

let S2N_KT_ZERO_SLOTS = prove
 (`!(conn:int64) (s:armstate) (nc:num) (cp:num->int64).
     read (memory :> bytes64(word_add conn (word 616))) s = word 0 /\
     read (memory :> bytes64(word_add conn (word 624))) s = word 0 /\
     read (memory :> bytes64(word_add conn (word 632))) s = word 0 /\
     read (memory :> bytes64(word_add conn (word 640))) s = word 0
     ==> !k. k < 4
             ==> read (memory :> bytes64(word_add conn (word(616 + 8 * k)))) s
               =
                 word 0 \/
                 (k < nc /\
                  read (memory :> bytes64(word_add conn
                                           (word(616 + 8 * k)))) s = cp k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL
   [UNDISCH_TAC `k < 4` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let s2n_kw_retry_tac (hr:thm) : tactic = fun (asl,w) ->
  let neg_tm =
    `~(FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello)
         (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = [])` in
  let negth = prove(mk_imp(concl hr, neg_tm),
    DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC (concl hr) THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC) in
  let neg = MP negth hr in
  let fnd p = snd(find (fun (_,th) -> p (concl th)) asl) in
  let f3 = fnd (fun c -> is_imp c && lhand c = neg_tm &&
                  can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "s2n_pol_curve_list")) c) in
  let h4 = CONV_RULE(DEPTH_CONV BETA_CONV)
             (REWRITE_RULE[S2N_KT_ALL4] (MP f3 neg)) in
  let kv = fst(dest_forall(concl h4)) in
  let body = snd(dest_imp(snd(dest_forall(concl h4)))) in
  let (a1,rest) = dest_disj body in
  let (kl,r2) = dest_conj rest in
  let (_,xk) = dest_conj r2 in
  let slotl = mk_abs(kv, lhs a1) in
  let xl = mk_abs(kv, xk) in
  let ll = rand(rand kl) in
  let ne = fnd (fun c -> c = `~((eccp:int64) = word 0)`) in
  let gh = fnd (fun c -> is_imp c && lhand c = `~((eccp:int64) = word 0)` &&
                  free_in `ecurves:int64` c) in
  let ghc = MP gh ne in
  let lem = SPECL [`conn:int64`; `s:armstate`; `override:int64`;
                   `cpolicy:int64`; `config:int64`; `eccp:int64`;
                   `ecnt:byte`; `ecurves:int64`; `ecv:num->int64`;
                   `eids:num->int16`] S2N_KT_POL_CURVE_LIST in
  let conjs = conjuncts(lhand(concl lem)) in
  let firsts = fst(chop_list 5 conjs) in
  let ths = map (fun c ->
      if c = `~((eccp:int64) = word 0)` then ne
      else fnd (fun x -> x = c)) firsts @ CONJUNCTS ghc in
  let th_pol = MP lem (end_itlist CONJ ths) in
  let (l1,l2) = CONJ_PAIR th_pol in
  let rs = CONV_RULE(DEPTH_CONV BETA_CONV)
    (SPECL [slotl; ll; `val(ecnt:byte)`; `ecv:num->int64`; xl]
           S2N_KT_RETRY_SLOTS) in
  let res = MP rs (end_itlist CONJ [l1; l2; h4]) in
  ACCEPT_TAC res (asl,w);;

let s2n_kw_slots_tac : tactic =
  FIRST_ASSUM(fun d ->
    if is_disj(concl d) && lhand(concl d) = s2n_kt_chs_nil then
      DISJ_CASES_THEN2
        (fun e ->
          FIRST_X_ASSUM(fun th ->
            if s2n_kt_imp_from (concl e) th then MP_TAC(MP th e)
            else NO_TAC) THEN
          REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
          CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
          MP_TAC(SPECL [`conn:int64`; `s:armstate`; `val(ecnt:byte)`;
                        `ecv:num->int64`] S2N_KT_ZERO_SLOTS) THEN
          ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                          DISCH_THEN ACCEPT_TAC])
        (fun hr -> s2n_kw_retry_tac hr) d
    else NO_TAC);;

let s2n_kw_wcurs_tac : tactic =
  SUBGOAL_THEN
   `!k. k < 4
        ==> read (memory :> bytes64(word_add conn (word(616 + 8 * k)))) s =
            word 0 \/
            (k < val(ecnt:byte) /\
             read (memory :> bytes64(word_add conn (word(616 + 8 * k)))) s =
             (ecv:num->int64) k)`
   (LABEL_TAC "slots") THENL [s2n_kw_slots_tac; ALL_TAC] THEN
  SUBGOAL_THEN
   `S2N_KW_CURS (val(ecnt:byte)) (ecv:num->int64) (eids:num->int16)
      (S2N_KT_GROUPS (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS
         (S2N_HSL_CH_HELLO (l:byte list))) ((iana:num->int16) 1))) c0e`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `c0e:num`; `val(ecnt:byte)`;
                  `ecv:num->int64`; `eids:num->int16`;
                  `S2N_KT_GROUPS (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS
                     (S2N_HSL_CH_HELLO (l:byte list)))
                     ((iana:num->int16) 1))`] S2N_KW_CURS_FROM) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "slots" ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The weak hypotheses at the instance and the stages of their proof.        *)
(* ------------------------------------------------------------------------- *)

let s2n_kw_pure_tac : tactic = fun (asl,w) ->
  let parsed = s2n_kt_find_asm asl (s2n_kt_head_is "S2N_CHV2_PARSED") in
  let pargs = snd(strip_comb(concl parsed)) in
  let c0e = el 0 pargs and c0 = el 1 pargs and md = el 2 pargs
  and nn = el 3 pargs and wc = el 4 pargs and fl8 = el 5 pargs
  and hello = el 6 pargs in
  let hargs = snd(strip_comb hello) in
  let hv = el 0 hargs and hr = el 1 hargs and hsid = el 2 hargs
  and hcs = el 3 hargs and hcm = el 4 hargs and hes = el 5 hargs in
  let cci_eq = s2n_kt_find_asm asl (fun c -> is_eq c && lhs c = `cci:num`) in
  let ccx_eq = s2n_kt_find_asm asl (fun c -> is_eq c && lhs c = `ccx:num`) in
  let (b,(_,x1)) = dest_cond (rhs(concl cci_eq)) in
  let v1 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
    x1))))))))
  in
  let v2 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
             (rhs(concl ccx_eq))))))))))
  in
  let dl = `\j. S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO (l:byte
    list)))
                 ((iana:num->int16) j)` in
  let th = SPECL [`pc:num`; `s:armstate`; `n:num`; `arr:int64`;
                  `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
                  `minv:num->int16`; dl; c0e; c0; `cci:num`; `ccx:num`; md;
                  `l:byte list`; wc; fl8; hv; hr; hsid; hcs; hcm; hes;
                  `hrest:byte list`; `ecnt:byte`; `ecv:num->int64`;
                  `eids:num->int16`; b; v1; v2; nn] S2N_KW_HYP_PURE2 in
  MP_TAC th (asl,w);;

let s2n_kw_st_core =
 ["kemx", S2N_KT_EXPAND_ALL_TAC;
  "scope", SUBGOAL_THEN
     `?es. hes = SOME es /\ ~(tls_find_ext (word 43) es = NONE) /\
           tls_find_ext (word 42) es = NONE` (LABEL_TAC "scope") THENL
     [MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`;
                    `tls_ev_msgs (tls_g_tr g)`; `body:byte list`;
                    `hv:int16`; `hr:byte list`; `hsid:byte list`;
                    `hcs:int16 list`; `hcm:byte list`;
                    `hes:tls_exts option`; `hrest:byte list`] S2N_KT_SCOPE2)
                      THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM(fun lb -> if concl lb = `(l:byte list) = body` then
            FIRST_ASSUM(fun dec ->
              if concl dec = `s2n_get_client_hello_gcc13_O2 (l:byte list) =
                SOME(ClientHello hv hr hsid hcs hcm hes,hrest)`
              then ACCEPT_TAC(REWRITE_RULE[lb] dec) else NO_TAC)
          else NO_TAC);
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC];
  "entry", SUBGOAL_THEN
     `S2N_KW_ENTRY c0e (val(ecnt:byte)) ecv eids
        (S2N_KT_GROUPS (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS
           (S2N_HSL_CH_HELLO (l:byte list))) ((iana:num->int16) 1)))`
     (LABEL_TAC "entry") THENL
     [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `c0e:num`; `val(ecnt:byte)`;
                    `ecv:num->int64`; `eids:num->int16`;
                    `S2N_KT_GROUPS (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS
                       (S2N_HSL_CH_HELLO (l:byte list)))
                       ((iana:num->int16) 1))`;
                    `tls_ev_msgs (tls_g_tr g) = []`] S2N_KW_ENTRY_FROM) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM(fun imp ->
            if concl imp = `~((eccp:int64) = word 0) ==> val(ecnt:byte) <= 4`
            then
              FIRST_ASSUM(fun ne -> if concl ne = `~((eccp:int64) = word 0)`
                then
                                      ACCEPT_TAC(MP imp ne) else NO_TAC)
            else NO_TAC);
          USE_THEN "fresh" (fun th -> ACCEPT_TAC(el 0 (CONJUNCTS th)));
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "fresh" (fun th -> ACCEPT_TAC(el 1 (CONJUNCTS th)));
          USE_THEN "fresh" (fun th -> ACCEPT_TAC(el 2 (CONJUNCTS th)));
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC];
  "ptsubst", FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      rhs(concl th) = `s2n_elp_bytes_gcc13_O2 ccx 2808 704`))];;

let s2n_kw_ants_tac =
  ANTS_TAC THENL
    [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     REPEAT CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       MP_TAC(ISPEC `read (memory :> bytes8 (word (pc + 1048896))) s`
         VAL_BOUND) THEN
       FIRST_ASSUM(fun th ->
         if concl th = `val (read (memory :> bytes8 (word (pc + 1048896))) s)
           = n`
         then REWRITE_TAC[th] else NO_TAC) THEN
       REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
         REWRITE_TAC[];
       X_GEN_TAC `j:num` THEN DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
         is_forall(concl th) && free_in `recvx:num->int64` (concl th))) THEN
       ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       X_GEN_TAC `j:num` THEN DISCH_TAC THEN
       FIRST_ASSUM(fun dec ->
         if concl dec = `s2n_get_client_hello_gcc13_O2 (l:byte list) =
              SOME(ClientHello hv hr hsid hcs hcm hes,hrest)`
         then MP_TAC(MATCH_MP S2N_HSL_CH_HELLO_SOME dec) else NO_TAC) THEN
       DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[S2N_HSL_CH_EXTS];
       USE_THEN "scope" ACCEPT_TAC;
       USE_THEN "entry" ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC];
     DISCH_THEN ACCEPT_TAC];;

(* the tactic of the lemma of the hypotheses HYP *)

let s2n_kw_intro2 =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `c0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC;;

let s2n_kt_kw_hyp_concl =
  `S2N_KW_HYP (n:num) (iana:num->int16) (resp:num->byte) (minv:num->int16)
      (d:num->(byte)list) (pt:num) (ccx:num) (val(ecnt:byte)) (ecv:num->int64)
      (eids:num->int16)`;;

let S2N_KT_INST_KWHYP_STMT =
  s2n_hsl_ch_mk_lemma [] [s2n_kt_inst_leaf true s2n_kt_kw_hyp_concl];;

let s2n_kw_stages =
  s2n_kt_st_prefix @ ["intro2", s2n_kw_intro2] @
  (match s2n_kw_st_core with
     [kemx; scope; entry; ptsubst] ->
       [kemx; scope; ("wcurs", s2n_kw_wcurs_tac); entry; ptsubst]
   | _ -> failwith "s2n_kw_st_core") @
  ["pure", s2n_kw_pure_tac; "ants", s2n_kw_ants_tac];;

(* ------------------------------------------------------------------------- *)
(* The leaves.                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_close_leaf (th:thm) : tactic = fun (asl,w) ->
  let cs = CONJUNCTS th in
  match (try Some(find (fun c -> aconv (concl c) w) cs) with Failure _ -> None)
  with
    Some c -> ACCEPT_TAC c (asl,w)
  | None ->
      let (vs,gb) = strip_forall w in
      let (a,bi) = dest_imp gb in
      let cand = find (fun c -> is_forall (concl c)) cs in
      let inst = SPECL vs cand in
      let th_bconj = MP inst (ASSUME a) in
      let proj = find (fun c -> aconv (concl c) bi) (CONJUNCTS th_bconj) in
      ACCEPT_TAC (GENL vs (DISCH a proj)) (asl,w);;

let s2n_kw_leaf_tac : tactic = fun (asl,w) ->
  let find_asm p = snd(find (fun (_,th) -> p (concl th)) asl) in
  let kwh = find_asm (fun c -> is_forall c &&
              can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "S2N_KW_HYP")) c) in
  let dec = find_asm (fun c -> is_eq c &&
              (match lhs c with
                 Comb(Const("s2n_get_client_hello_gcc13_O2",_),_) -> true
               | _ -> false)) in
  let (hello,hrest) = dest_pair(rand(rhs(concl dec))) in
  let hargs = snd(strip_comb hello) in
  let hv = el 0 hargs and hr = el 1 hargs and hsid = el 2 hargs
  and hcs = el 3 hargs and hcm = el 4 hargs and hes = el 5 hargs in
  let parsed = find_asm (s2n_kt_head_is "S2N_CHV2_PARSED") in
  let c0 = el 1 (snd(strip_comb(concl parsed))) in
  let cci_eq = find_asm (fun c -> is_eq c && lhs c = `cci:num`) in
  let ccx_eq = find_asm (fun c -> is_eq c && lhs c = `ccx:num`) in
  let pt_eq = find_asm (fun c -> is_eq c && is_var(lhs c) &&
                rhs c = `s2n_elp_bytes_gcc13_O2 ccx 2808 704`) in
  let ptv = lhs(concl pt_eq) in
  let ne = find_asm (fun c -> c = `~((eccp:int64) = word 0)`) in
  let reach = find_asm (s2n_kt_head_is "s2n_elg_reach_gcc13_O2") in
  let rargs = snd(strip_comb(concl reach)) in
  let m' = el (length rargs - 2) rargs and ccp = el (length rargs - 1) rargs in
  let t2 = MP (SPECL [hv;hr;hsid;hcs;hcm;hes;hrest] kwh) dec in
  let t4 = MP (SPEC c0 t2) parsed in
  let t6 = MP (SPECL [`cci:num`;`ccx:num`;ptv] t4)
              (end_itlist CONJ [cci_eq; ccx_eq; pt_eq]) in
  let t7 = MP t6 ne in
  let pure = SPECL [`mdr:num->int64->num->byte list->bool`; s2n_kt_hyp_dl;
                    `ccx:num`; `m:num`; `n:num`; `iana:num->int16`;
                    `resp:num->byte`; `minv:num->int16`; ptv; `ecnt:byte`;
                    `ecv:num->int64`; `eids:num->int16`; `cvsz:num->byte`;
                    `cvnid:num->int32`; `kv:num->int64->kex_obj option`;
                    `pt:tls_ptf`; `config:int64`; `override:int64`;
                    `cpolicy:int64`; `gp:int64`; `cnt:byte`; `idv:num`]
                   S2N_KW_PURE in
  let p1 = CONV_RULE(DEPTH_CONV BETA_CONV) (MP pure t7) in
  let fin = MP (SPECL [m';ccp] p1) reach in
  s2n_kt_close_leaf fin (asl,w);;

let s2n_kw_leaf_intro =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `c0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC;;


(* ------------------------------------------------------------------------- *)
(* The lemmas.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INST_KWHYP =
  let th = prove(S2N_KT_INST_KWHYP_STMT,
                 EVERY (map snd s2n_kw_stages)) in
  fun () -> th;;

let S2N_KT_INST_KT =
  let th = prove(S2N_KT_INST_KT_STMT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun ante ->
      ASSUME_TAC(MATCH_MP (SPEC_ALL(S2N_KT_INST_KWHYP())) ante)) THEN
    REPEAT CONJ_TAC THEN
    s2n_kw_leaf_intro THEN s2n_kw_leaf_tac) in
  fun () -> th;;
