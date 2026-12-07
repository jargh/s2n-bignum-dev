(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The cipher suite that s2n_process_client_hello stores is legal for the    *)
(* hello and the configuration (lemmas only, no machine code). The           *)
(* decision is s2n_prch_res_gcc13_O2 of s2n_process_client_hello_spec.ml     *)
(* (the loop of s2n_set_cipher_as_server_spec.ml over the suites of the      *)
(* cipher preferences of the policy, in the server's order): when it         *)
(* returns (0,p), p is the suite i of the preferences whose IANA value is    *)
(* in the client's list and whose minimum version is above TLS 1.2 just      *)
(* when the actual version is (S2N_CHB_PRCH_RES, by induction over the       *)
(* loop: S2N_CHB_LOOP_RESULT says that the choice is the choice of one of    *)
(* the suites that the loop judged to be a candidate). With the list e of    *)
(* the client's codes read from the wire (S2N_CHB_SUITES_E of                *)
(* s2n_ch_bridge_decode.ml gives e k = the k-th suite of the hello) and      *)
(* the configuration read through the pointers (s2n_cfg_rel gives            *)
(* s2n_suites_rel of the array of the suites of the policy, whose IANA       *)
(* values are tls_cfg_suites cfg: S2N_CHB_SUITES_REL_EL), the suite is       *)
(* tls_suite_legal (S2N_CHB_SUITE_LEGAL), and the IANA value of the suite    *)
(* that the connection stores at the crypto parameters, s2n_conn_suite       *)
(* conn s of the invariant, is the one chosen (S2N_CHB_SUITE_CHOICE). The    *)
(* one fact about the tables of the image that the lemmas need, and the      *)
(* invariant does not give, is s2n_chb_suite_table: a suite of the policy    *)
(* whose minimum version is above TLS 1.2 is one of the TLS 1.3 suites of    *)
(* tls_suite_known (the policies of the image list only the three suites     *)
(* of RFC 8446 B.4 with that version). The last lemma is for the second      *)
(* ClientHello after a HelloRetryRequest: the code compares the IANA bytes   *)
(* la of the suite stored by the first one with those of the new suite       *)
(* (S2N_CHB_SUITE_SAME: the equality of the bytes is the equality of the     *)
(* suites, so that the new suite is the one of the HelloRetryRequest).       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_internal.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 1. The result of the loop that chooses the suite.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_LOOP_RESULT = prove
 (`!(g:num->num#int64#bool) st n i f l p lo N.
     lo <= i /\ i + n = N /\
     (~(f = word 0) ==> ?k. lo <= k /\ k < N /\ 3 <= FST(g k) /\
                            FST(SND(g k)) = f) /\
     (~(l = word 0) ==> ?k. lo <= k /\ k < N /\ 3 <= FST(g k) /\
                            FST(SND(g k)) = l) /\
     s2n_sca_loop_gcc13_O2 n i g st f l = (0,p)
     ==> ?k. lo <= k /\ k < N /\ 3 <= FST(g k) /\ FST(SND(g k)) = p`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sca_loop_gcc13_O2] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      is_cond(lhs(concl th)))) THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[PAIR_EQ; ARITH_EQ] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sca_loop_gcc13_O2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    is_cond(lhs(concl th)))) THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 0` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    REMOVE_THEN "IH" (MP_TAC o SPECL [`i + 1`; `f:int64`; `l:int64`;
      `p:int64`; `lo:num`; `N:num`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 1` THEN
  ASM_REWRITE_TAC[ARITH_EQ; PAIR_EQ] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 2` THEN
  ASM_REWRITE_TAC[ARITH_EQ; PAIR_EQ] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 3` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    REMOVE_THEN "IH" (MP_TAC o SPECL [`i + 1`; `f:int64`;
      `(if l = word 0 then FST(SND((g:num->num#int64#bool) i)) else l)`;
      `p:int64`; `lo:num`; `N:num`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_ARITH_TAC;
        CONJ_TAC THENL
         [ASM_ARITH_TAC;
          COND_CASES_TAC THENL
           [DISCH_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
            ASM_ARITH_TAC;
            ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `st \/ SND(SND((g:num->num#int64#bool) i))` THEN
  ASM_REWRITE_TAC[PAIR_EQ] THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `i:num` THEN ASM_ARITH_TAC;
    DISCH_TAC THEN
    REMOVE_THEN "IH" (MP_TAC o SPECL [`i + 1`;
      `(if f = word 0 then FST(SND((g:num->num#int64#bool) i)) else f)`;
      `l:int64`; `p:int64`; `lo:num`; `N:num`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_ARITH_TAC;
        CONJ_TAC THENL
         [ASM_ARITH_TAC;
          COND_CASES_TAC THENL
           [DISCH_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
            ASM_ARITH_TAC;
            ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]];
      ASM_MESON_TAC[]]]);;

let S2N_CHB_CAND = prove
 (`!listed vcl avail authok ksnull ksr ksb cfgnull cr pskok lowv p h.
     3 <= FST(s2n_sca_cand_gcc13_O2 listed vcl avail authok ksnull ksr ksb
                cfgnull cr pskok lowv p h)
     ==> listed /\ vcl /\ avail /\ authok /\
         FST(SND(s2n_sca_cand_gcc13_O2 listed vcl avail authok ksnull ksr ksb
                   cfgnull cr pskok lowv p h)) = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sca_cand_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[FST; SND; ARITH_RULE
    `(3 <= 0 <=> F) /\ (3 <= 1 <=> F) /\ (3 <= 2 <=> F)`] THEN
  ASM_MESON_TAC[]);;

let S2N_CHB_PRCH_RES = prove
 (`!pc wire cnt ncs av psk hm ex wcf em wm dc cs csv svv r b cr fs fc ciph
    boost v rafn cifn e p.
     s2n_prch_res_gcc13_O2 pc wire cnt ncs av psk hm ex wcf em wm dc cs csv
       svv r b cr fs fc ciph boost v rafn cifn e = (0,p)
     ==> ?k. k < val ncs /\ p = s2n_sca_eff_gcc13_O2 av cs csv k /\
             s2n_sca_listed_gcc13_O2 e (val cnt)
               (s2n_sca_iana_gcc13_O2 (csv k)) /\
             (33 < val av <=> 33 < s2n_sca_field_gcc13_O2 (csv k) 100 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_prch_res_gcc13_O2] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s2n_sca_g_gcc13_O2 e (val(cnt:int16)) av psk hm pc ex wcf em
                  wm dc cs csv svv r b cr fs fc ciph`;
                `~s2n_sca_boost_gcc13_O2 pc wire boost v rafn cifn`;
                `val(ncs:int16)`; `0`; `word 0:int64`; `word 0:int64`;
                `p:int64`; `0`; `val(ncs:int16)`] S2N_CHB_LOOP_RESULT) THEN
  ASM_REWRITE_TAC[LE_REFL; ADD_CLAUSES] THEN
  STRIP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CHB_CAND o
    REWRITE_RULE[s2n_sca_g_gcc13_O2] o
    check (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
      (try fst(dest_const(rator(rator(concl th)))) = "<="
       with _ -> false))) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_sca_g_gcc13_O2] o
    check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(rator(lhs(concl th)))) = "FST"
       with _ -> false))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The suites of the configuration through the pointers, and the     *)
(* legality of the suite.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_RD_BE16 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 2 <= n
     ==> s2n_rd_be16 (word_add a (word k)) s =
         word(256 * s2n_sca_field_gcc13_O2 d k 1 +
              s2n_sca_field_gcc13_O2 d (k + 1) 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_rd_be16] THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `k:num`; `s:armstate`]
    S2N_CHB_READ_BYTES8) THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `k + 1`; `s:armstate`]
    S2N_CHB_READ_BYTES8) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8; s2n_sca_field_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MULT_CLAUSES; ARITH_RULE `8 * (k + 1) = 8 * k + 8`; EXP_ADD]);;

let S2N_CHB_SUITES_REL_EL = prove
 (`!l (arr:int64) s j. s2n_suites_rel arr l s /\ j < LENGTH l
     ==> EL j l = s2n_rd_be16 (word_add (read (memory :> bytes64
            (word_add arr (word(8 * j)))) s) (word 24)) s`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `j:num` num_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[s2n_suites_rel; EL; HD; MULT_CLAUSES; WORD_ADD_0] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[s2n_suites_rel; EL; TL; LT_SUC] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add arr (word 8):int64`;
                                  `s:armstate`; `n:num`]) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `8 + 8 * n = 8 * SUC n` (fun th -> REWRITE_TAC[th]) THEN
    ARITH_TAC]);;

let s2n_chb_suite_table = new_definition
 `s2n_chb_suite_table (csv:num->num) n <=>
    !i. i < n ==> (33 < s2n_sca_field_gcc13_O2 (csv i) 100 1
                   ==> tls_suite_known (s2n_sca_iana_gcc13_O2 (csv i)))`;;

let S2N_CHB_SUITE_LEGAL = prove
 (`!(cfg:tls_cfg) (ch:tls_client_hello) (e:num->int16) (cnt:int16)
    (ncs:int16) (av:byte) (cs:num->int64) (csv:num->num) (suites:int64)
    (s:armstate) (k:num).
     LENGTH(tls_ch_suites ch) = val cnt /\
     (!i. i < val cnt ==> e i = EL i (tls_ch_suites ch)) /\
     LENGTH(tls_cfg_suites cfg) = val ncs /\
     s2n_suites_rel suites (tls_cfg_suites cfg) s /\
     (!i. i < val ncs
          ==> read (memory :> bytes64(word_add suites (word(8 * i)))) s =
              cs i /\
              read (memory :> bytes(cs i,104)) s = csv i) /\
     s2n_chb_suite_table csv (val ncs) /\
     k < val ncs /\ 33 < val av /\
     s2n_sca_listed_gcc13_O2 e (val cnt) (s2n_sca_iana_gcc13_O2 (csv k)) /\
     (33 < val av <=> 33 < s2n_sca_field_gcc13_O2 (csv k) 100 1)
     ==> tls_suite_legal cfg ch (s2n_sca_iana_gcc13_O2 (csv k)) /\
         s2n_rd_be16 (word_add (cs k) (word 24)) s =
         s2n_sca_iana_gcc13_O2 (csv k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64(word_add suites (word(8 * k)))) s =
                (cs:num->int64) k /\
                read (memory :> bytes((cs:num->int64) k,104)) s =
                (csv:num->num) k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_rd_be16 (word_add ((cs:num->int64) k) (word 24)) s =
                s2n_sca_iana_gcc13_O2 ((csv:num->num) k)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(cs:num->int64) k`; `104`; `(csv:num->num) k`; `24`;
                  `s:armstate`] S2N_CHB_RD_BE16) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[s2n_sca_iana_gcc13_O2] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_suite_legal] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> try
      fst(dest_const(rator(rator(rator(concl th))))) =
      "s2n_sca_listed_gcc13_O2" with _ -> false)) THEN
    REWRITE_TAC[s2n_sca_listed_gcc13_O2] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && free_in `tls_ch_suites ch` (concl th) &&
      not(free_in `ncs:int16` (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MEM_EL THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `k < LENGTH(tls_cfg_suites cfg)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `EL k (tls_cfg_suites cfg) =
                  s2n_sca_iana_gcc13_O2 ((csv:num->num) k)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`tls_cfg_suites cfg`; `suites:int64`; `s:armstate`;
                    `k:num`] S2N_CHB_SUITES_REL_EL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `MEM (EL k (tls_cfg_suites cfg)) (tls_cfg_suites cfg)`
     MP_TAC THENL
     [MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_chb_suite_table] o
      check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
        "s2n_chb_suite_table" with _ -> false)) THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let S2N_CHB_SUITE_CHOICE = prove
 (`!pc wire cnt (ncs:int16) (av:byte) psk hm ex wcf em wm dc
    (cs:num->int64) (csv:num->num) svv r b cr fs fc ciph boost v rafn cifn e
    (cfg:tls_cfg) (ch:tls_client_hello) (suites:int64) (s:armstate)
    (conn:int64) (sec:int64) (p:int64).
     s2n_prch_res_gcc13_O2 pc wire cnt ncs av psk hm ex wcf em wm dc cs csv
       svv r b cr fs fc ciph boost v rafn cifn e = (0,p) /\
     33 < val av /\
     LENGTH(tls_ch_suites ch) = val cnt /\
     (!i. i < val cnt ==> e i = EL i (tls_ch_suites ch)) /\
     LENGTH(tls_cfg_suites cfg) = val ncs /\
     s2n_suites_rel suites (tls_cfg_suites cfg) s /\
     (!i. i < val ncs
          ==> read (memory :> bytes64(word_add suites (word(8 * i)))) s =
              cs i /\
              read (memory :> bytes(cs i,104)) s = csv i) /\
     s2n_chb_suite_table csv (val ncs) /\
     read (memory :> bytes64(word_add conn (word s2n_connection__secure))) s =
     sec /\
     read (memory :> bytes64 sec) s = p
     ==> tls_suite_legal cfg ch (s2n_conn_suite conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `wire:int64`; `cnt:int16`; `ncs:int16`; `av:byte`;
    `psk:int64`; `hm:int32`; `ex:byte`; `wcf:byte`; `em:num->int64`;
    `wm:num->int64`; `dc:num->int64`; `cs:num->int64`; `csv:num->num`;
    `svv:num->num`; `r:num->int32`; `b:num->byte`; `cr:num->int32`;
    `fs:num->int64`; `fc:num->int64`; `ciph:num->int64`; `boost:byte`;
    `v:int16`; `rafn:num->int64`; `cifn:num->int64`; `e:num->int16`;
    `p:int64`] S2N_CHB_PRCH_RES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `ch:tls_client_hello`; `e:num->int16`;
    `cnt:int16`; `ncs:int16`; `av:byte`; `cs:num->int64`; `csv:num->num`;
    `suites:int64`; `s:armstate`; `k:num`] S2N_CHB_SUITE_LEGAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:int64) = (cs:num->int64) k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_sca_eff_gcc13_O2] THEN
    SUBGOAL_THEN `~(av:byte = word 30)` (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `33 < val(word 30:byte)` THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `(p:int64) =
      s2n_sca_eff_gcc13_O2 (av:byte) (cs:num->int64) (csv:num->num) (k:num)`
    then ALL_TAC else failwith "") THEN
  SUBGOAL_THEN
   `s2n_conn_suite conn s = s2n_sca_iana_gcc13_O2 ((csv:num->num) k)`
   ASSUME_TAC THENL
   [REWRITE_TAC[s2n_conn_suite; WORD_ADD_0] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* PART 3. The second ClientHello: the IANA bytes of the suite are those     *)
(* that the first one stored.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_RD_BE16_BYTELIST = prove
 (`!(a:int64) s. tls_u16 (s2n_rd_be16 a s) = read (memory :> bytelist(a,2)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rd_be16; tls_u16; tls_uint] THEN
  REWRITE_TAC[TWO; ONE; READ_COMPONENT_COMPOSE; bytelist_clauses;
              BYTES8_WBYTES] THEN
  REWRITE_TAC[GSYM TWO; GSYM ONE] THEN
  ABBREV_TAC `x = read memory (s:armstate) (a:int64)` THEN
  ABBREV_TAC `y = read memory (s:armstate) (word_add (a:int64) (word 1))` THEN
  REWRITE_TAC[VAL_READ_WBYTES; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[READ_BYTES_1] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`256 * val(x:byte) + val(y:byte)`; `256`; `val(x:byte)`;
                `val(y:byte)`] DIVMOD_UNIQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(word(256 * val(x:byte) + val(y:byte)):int16) =
                256 * val x + val y` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TWO; ONE; bytelist_of_num; REVERSE; APPEND; WORD_VAL] THEN
  SUBGOAL_THEN `val(x:byte) MOD 256 = val x` (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WORD_VAL; APPEND]);;

let S2N_CHB_SUITE_SAME = prove
 (`!(c:int16) (a:int64) (la:byte list) s.
     la = tls_u16 c /\ read (memory :> bytelist(a,2)) s = la
     ==> s2n_rd_be16 a s = c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CHB_U16_INJ THEN
  ASM_REWRITE_TAC[S2N_CHB_RD_BE16_BYTELIST]);;
