(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The abstract sanity theorems of the top-level theorem (TOPLEVEL_DESIGN.md *)
(* 3.2 and 6.5), which need no code: C1 with the two flags (a step with a    *)
(* fair send callback is never blocked on write, a step with a fair receive  *)
(* callback that ends blocked on read has read everything that the peer had  *)
(* delivered and no legal trace over the bytes read that ends in CONNECTED   *)
(* has the same ServerHello and shared secret), a legal trace is a run of    *)
(* the machine of RFC 8446, A.2, and a legal trace that ends in CONNECTED is *)
(* a complete server handshake of tls13_server.ml with its                   *)
(* change_cipher_spec records (RFC 8446, 5 and D.4). The statements are in   *)
(* tls13_server_machine.ml.                                                  *)
(* ========================================================================= *)

needs "common/tls13_server_machine.ml";;
needs "common/tls13_server_lemmas.ml";;

(* ===================================================================== *)
(* 1. C1, write side and read side (first part)                          *)
(* ===================================================================== *)

let TLS_C1_WRITE = prove(TLS_C1_WRITE_STMT,
  REWRITE_TAC[tls_step; tls_oc_post; NOT_CLAUSES; AND_CLAUSES]);;

let TLS_C1_READ_ALL = prove(TLS_C1_READ_ALL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_step; tls_oc_post] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `SUB_LIST (k,LENGTH (tls_g_inp g) - k) (tls_g_inp g) = []`
    ASSUME_TAC THENL
   [ACCEPT_TAC(TRANS
      (SYM(ASSUME `tls_g_inp g' = SUB_LIST (k,LENGTH (tls_g_inp g) - k)
                                           (tls_g_inp g)`))
      (ASSUME `tls_g_inp g' = []:byte list`));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tls_g_inp g`; `k:num`] SUB_LIST_TOPSPLIT) THEN
  ASM_REWRITE_TAC[APPEND_NIL] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let TLS_SRV_TRACE_RUN = prove(TLS_SRV_TRACE_RUN_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  STRIP_TAC THEN EXISTS_TAC `rs:tls_server_record_event list` THEN
  ASM_REWRITE_TAC[]);;

(* ===================================================================== *)
(* 2. Records: the decomposition of the bytes read into records is       *)
(*    unique under fixed keys (tls_wire_in)                              *)
(* ===================================================================== *)

(* a record followed by anything is not an incomplete record *)
let TLS_REC_PREFIX_NOT_INCOMPLETE = prove
 (`!t v (d:byte list) X. LENGTH d < 65536
      ==> ~tls_rec_incomplete (APPEND (tls_record(t,v,d)) X)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP LIST2 (SPEC `v:int16` LENGTH_TLS_U16)) THEN
  MP_TAC(MATCH_MP LIST2 (SPECL [`2`; `LENGTH(d:byte list)`] LENGTH_TLS_UINT))
    THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:byte`; `e:byte`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:byte`; `b:byte`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `tls_num [c:byte;e] = LENGTH(d:byte list)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `tls_uint 2 (LENGTH(d:byte list)) =
     [c:byte;e]`)] THEN
    REWRITE_TAC[TLS_NUM_TLS_UINT] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[tls_rec_incomplete; tls_record; tls_vector; APPEND] THEN
  ASM_REWRITE_TAC[APPEND] THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ARITH_RULE `4 = SUC 3`;
              ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`; EL; HD; TL;
              APPEND] THEN
  ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN
  ARITH_TAC);;

let W22_23 = prove(`~(word 22:byte = word 23)`, CONV_TAC WORD_REDUCE_CONV);;
let W20_23 = prove(`~(word 20:byte = word 23)`, CONV_TAC WORD_REDUCE_CONV);;
let W21_23 = prove(`~(word 21:byte = word 23)`, CONV_TAC WORD_REDUCE_CONV);;
let W23_20 = prove(`~(word 23:byte = word 20)`, CONV_TAC WORD_REDUCE_CONV);;
let W23_21 = prove(`~(word 23:byte = word 21)`, CONV_TAC WORD_REDUCE_CONV);;

(* the first record of a view of the wire: its bytes are a record (any type, *)
(* length below 2^16), and it is protected iff the type byte is 23           *)
let TLS_WIRE_IN_HEAD = prove
 (`!P c ss ms sn t d prot rs R0.
     tls_wire_in P c ss ms sn (CONS (TlsRec t d prot) rs) R0
     ==> ?r R' t' v' (d':byte list).
           R0 = APPEND r R' /\ r = tls_record(t',v',d') /\ LENGTH d' < 65536 /\
           (prot <=> t' = word 23) /\
           (prot ==> tls_unprotect (tls_p_OPEN P) (tls_suite_aead c)
                       (tls_c_hs_key P c ss ms) (tls_c_hs_iv P c ss ms)
                       sn r t d /\
                     tls_wire_in P c ss ms (sn + 1) rs R') /\
           (~prot ==> t' = t /\ d' = d /\ tls_wire_in P c ss ms sn rs R')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_wire_in] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `R':byte list`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`r:byte list`; `R':byte list`] THEN
  ASM_CASES_TAC `prot:bool` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[COND_CLAUSES] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
      try fst(dest_const t) = "tls_unprotect" with _ -> false)) (concl th)))
        THEN
    REWRITE_TAC[tls_unprotect] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:byte list` (X_CHOOSE_THEN `inner:byte list`
      (X_CHOOSE_THEN `pad:num` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
      try fst(dest_const t) = "tls_get_ciphertext" with _ -> false))
      (concl th))) THEN
    REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_CIPHERTEXT;
                tls_ciphertext_wf; tls_bounded] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`word 23:byte`; `word 771:int16`; `e:byte list`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      UNDISCH_TAC `LENGTH (e:byte list) <= 2 EXP 14 + 256` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      REFL_TAC;
      MAP_EVERY EXISTS_TAC [`e:byte list`; `inner:byte list`; `pad:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[COND_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `v:int16` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`t:byte`; `v:int16`; `d:byte list`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
      is_disj(concl th))) THEN
    ASM_REWRITE_TAC[W22_23; W20_23; W21_23]]);;

let TLS_UNPROTECT_UNIQ = prove
 (`!OPEN a k iv sn r t d t2 d2.
     tls_unprotect OPEN a k iv sn r t d /\ tls_unprotect OPEN a k iv sn r t2 d2
     ==> t = t2 /\ d = d2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_unprotect] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `e:byte list` (X_CHOOSE_THEN `inner:byte list`
       (X_CHOOSE_THEN `pad:num` STRIP_ASSUME_TAC)))
    (X_CHOOSE_THEN `e2:byte list` (X_CHOOSE_THEN `inner2:byte list`
       (X_CHOOSE_THEN `pad2:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `e2:byte list = e` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `tls_decode tls_get_ciphertext r = SOME (word 23:byte,word
     771:int16,e2)` THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `inner2:byte list = inner` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[option_INJ]; ALL_TAC] THEN
  ASM_MESON_TAC[option_INJ; PAIR_EQ]);;

(* a record that opens is a protected record: the bytes are an encrypted     *)
(* record of the type 23 (the class X13 uses it for the record after those   *)
(* of a view)                                                                *)
let TLS_UNPROTECT_RECORD = prove
 (`!OPEN a k iv sn r t d.
     tls_unprotect OPEN a k iv sn r t d
     ==> ?e. r = tls_record(word 23,word 771,e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_unprotect] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:byte list` (X_CHOOSE_THEN `inner:byte list`
    (X_CHOOSE_THEN `pad:num` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
    try fst(dest_const t) = "tls_get_ciphertext" with _ -> false))
    (concl th))) THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_CIPHERTEXT;
              tls_ciphertext_wf; tls_bounded] THEN
  STRIP_TAC THEN EXISTS_TAC `e:byte list` THEN ASM_REWRITE_TAC[]);;

(* the record of a close_notify (class X13) is a record of the type 21 (the  *)
(* plaintext one) or 23 (the protected one)                                  *)
let TLS_CLOSE_NOTIFY_REC_SHAPE = prove
 (`!P ss tr ri r. tls_close_notify_rec P ss tr ri r
     ==> ?t v e. r = tls_record(t,v,e) /\ (t = word 21 \/ t = word 23)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_close_notify_rec] THEN
  DISCH_THEN(X_CHOOSE_THEN `lv:byte` DISJ_CASES_TAC) THENL
   [POP_ASSUM(X_CHOOSE_THEN `v:int16` ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`word 21:byte`; `v:int16`; `[lv:byte; word 0]`] THEN
    ASM_REWRITE_TAC[];
    POP_ASSUM(MP_TAC o MATCH_MP TLS_UNPROTECT_RECORD) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:byte list` ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`word 23:byte`; `word 771:int16`; `e:byte list`] THEN
    ASM_REWRITE_TAC[]]);;

(* the record of a change_cipher_spec (class X8) is a record of the type 20  *)
(* (the plaintext one) or 23 (the protected one)                             *)
let TLS_CCS_REC_SHAPE = prove
 (`!P ss tr ri r. tls_ccs_rec P ss tr ri r
     ==> ?t v e. r = tls_record(t,v,e) /\ (t = word 20 \/ t = word 23)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ccs_rec] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:byte` DISJ_CASES_TAC) THENL
   [POP_ASSUM(X_CHOOSE_THEN `v:int16` ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`word 20:byte`; `v:int16`; `[u:byte]`] THEN
    ASM_REWRITE_TAC[];
    POP_ASSUM(MP_TAC o MATCH_MP TLS_UNPROTECT_RECORD) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:byte list` ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`word 23:byte`; `word 771:int16`; `e:byte list`] THEN
    ASM_REWRITE_TAC[]]);;

let uniq_take th_tm = FIRST_X_ASSUM(fun th ->
  if concl th = th_tm then SUBST_ALL_TAC th else NO_TAC);;
let uniq_use_imp a = FIRST_X_ASSUM(fun th ->
  try let (l,_) = dest_imp (concl th) in
      if l = a then STRIP_ASSUME_TAC(MP th (ASSUME a)) else NO_TAC
  with Failure _ -> NO_TAC);;

let TLS_WIRE_IN_HEAD_UNIQ = prove
 (`!P c ss ms sn t0 d p t4 d4 p4 rs1 rs2 R0a R0b rest1 rest2.
     tls_wire_in P c ss ms sn (CONS (TlsRec t0 d p) rs1) R0a /\
     tls_wire_in P c ss ms sn (CONS (TlsRec t4 d4 p4) rs2) R0b /\
     APPEND R0a rest1 = APPEND R0b rest2
     ==> t0 = t4 /\ d = d4 /\ p = p4 /\
         ?r R1 R2 sn'. R0a = APPEND r R1 /\ R0b = APPEND r R2 /\
           tls_wire_in P c ss ms sn' rs1 R1 /\
           tls_wire_in P c ss ms sn' rs2 R2 /\
           APPEND R1 rest1 = APPEND R2 rest2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP TLS_WIRE_IN_HEAD)
    (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP TLS_WIRE_IN_HEAD) ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:byte list` (X_CHOOSE_THEN `R2:byte list`
    (X_CHOOSE_THEN `t3:byte` (X_CHOOSE_THEN `v3:int16`
    (X_CHOOSE_THEN `d3:byte list` STRIP_ASSUME_TAC))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:byte list` (X_CHOOSE_THEN `R1:byte list`
    (X_CHOOSE_THEN `t1:byte` (X_CHOOSE_THEN `v1:int16`
    (X_CHOOSE_THEN `d1:byte list` STRIP_ASSUME_TAC))))) THEN
  uniq_take `(R0b:byte list) = APPEND (r2:byte list) (R2:byte list)` THEN
  uniq_take `(R0a:byte list) = APPEND (r1:byte list) (R1:byte list)` THEN
  uniq_take `(r2:byte list) = tls_record (t3:byte,v3:int16,d3:byte list)` THEN
  uniq_take `(r1:byte list) = tls_record (t1:byte,v1:int16,d1:byte list)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM APPEND_ASSOC]) THEN
  MP_TAC(SPECL [`t1:byte`; `v1:int16`; `d1:byte list`;
                `APPEND (R1:byte list) rest1`; `t3:byte`; `v3:int16`;
                `d3:byte list`; `APPEND (R2:byte list) rest2`]
               TLS_RECORD_PREFIX_EQ) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  (uniq_take `(t3:byte) = t1` ORELSE uniq_take `(t1:byte) = t3`) THEN
  (uniq_take `(v3:int16) = v1` ORELSE uniq_take `(v1:int16) = v3`) THEN
  (uniq_take `(d3:byte list) = d1` ORELSE uniq_take `(d1:byte list) = d3`) THEN
  SUBGOAL_THEN `(p:bool) <=> p4` ASSUME_TAC THENL
   [ACCEPT_TAC(TRANS (ASSUME `(p:bool) <=> (t3:byte) = word 23`)
                     (SYM(ASSUME `(p4:bool) <=> (t3:byte) = word 23`)));
    ALL_TAC] THEN
  ASM_CASES_TAC `p:bool` THENL
   [SUBGOAL_THEN `p4:bool` ASSUME_TAC THENL
     [ACCEPT_TAC(EQ_MP (ASSUME `(p:bool) <=> p4`) (ASSUME `p:bool`));
      ALL_TAC] THEN
    uniq_use_imp `p:bool` THEN uniq_use_imp `p4:bool` THEN
    MP_TAC(ISPECL [`tls_p_OPEN P`; `tls_suite_aead c`;
       `tls_c_hs_key P c ss ms`; `tls_c_hs_iv P c ss ms`; `sn:num`;
       `tls_record(t3:byte,v3:int16,d3:byte list)`;
       `t0:byte`; `d:byte list`; `t4:byte`; `d4:byte list`]
       TLS_UNPROTECT_UNIQ) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY EXISTS_TAC [`tls_record(t3:byte,v3:int16,d3:byte list)`;
                            `R1:byte list`; `R2:byte list`; `sn + 1`] THEN
      REPEAT CONJ_TAC THEN
      FIRST [MATCH_ACCEPT_TAC EQ_REFL; FIRST_ASSUM ACCEPT_TAC]];
    SUBGOAL_THEN `~p4` ASSUME_TAC THENL
     [ACCEPT_TAC(EQ_MP (AP_TERM `(~):bool->bool` (ASSUME `(p:bool) <=> p4`))
                       (ASSUME `~p`)); ALL_TAC] THEN
    uniq_use_imp `~p` THEN uniq_use_imp `~p4` THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(TRANS (SYM(ASSUME `(t3:byte) = t0`))
                       (ASSUME `(t3:byte) = t4`));
      ACCEPT_TAC(TRANS (SYM(ASSUME `(d3:byte list) = d`))
                       (ASSUME `(d3:byte list) = d4`));
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY EXISTS_TAC [`tls_record(t3:byte,v3:int16,d3:byte list)`;
                            `R1:byte list`; `R2:byte list`; `sn:num`] THEN
      REPEAT CONJ_TAC THEN
      FIRST [MATCH_ACCEPT_TAC EQ_REFL; FIRST_ASSUM ACCEPT_TAC]]]);;
let TLS_WIRE_IN_CONS_NOT_INCOMPLETE = prove
 (`!P c ss ms sn h t R0 (rest:byte list).
     tls_wire_in P c ss ms sn (CONS h t) R0
     ==> ~tls_rec_incomplete (APPEND R0 rest)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:byte` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TLS_WIRE_IN_HEAD) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `R1:byte list`
    (X_CHOOSE_THEN `t1:byte` (X_CHOOSE_THEN `v1:int16`
    (X_CHOOSE_THEN `d1:byte list` STRIP_ASSUME_TAC))))) THEN
  uniq_take `(R0:byte list) = APPEND (r:byte list) (R1:byte list)` THEN
  uniq_take `(r:byte list) = tls_record (t1:byte,v1:int16,d1:byte list)` THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN
  MATCH_MP_TAC TLS_REC_PREFIX_NOT_INCOMPLETE THEN FIRST_ASSUM ACCEPT_TAC);;
let TLS_WIRE_IN_UNIQ = prove
 (`!ri1 ri2 P c ss ms sn R0a R0b rest1 rest2.
     tls_wire_in P c ss ms sn ri1 R0a /\ tls_wire_in P c ss ms sn ri2 R0b /\
     APPEND R0a rest1 = APPEND R0b rest2 /\
     tls_rec_incomplete rest1 /\ tls_rec_incomplete rest2
     ==> ri1 = ri2 /\ R0a = R0b`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `h2:tls_rec` (X_CHOOSE_THEN `t2:tls_rec list`
      SUBST_ALL_TAC)) (ISPEC `ri2:tls_rec list` list_CASES) THENL
   [(* nil, nil *)
    REWRITE_TAC[TLS_WIRE_IN_NIL2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    (* nil, cons *)
    STRIP_TAC THEN
    SUBGOAL_THEN `(R0a:byte list) = []` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `tls_wire_in P c ss ms sn ([]:tls_rec list) R0a` THEN
      REWRITE_TAC[TLS_WIRE_IN_NIL2]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[APPEND]) THEN
    uniq_take `(rest1:byte list) = APPEND (R0b:byte list) rest2` THEN
    FIRST_X_ASSUM(fun th ->
      CONTR_TAC(MP (NOT_ELIM (SPEC `rest2:byte list`
                  (MATCH_MP TLS_WIRE_IN_CONS_NOT_INCOMPLETE th)))
                (ASSUME `tls_rec_incomplete (APPEND (R0b:byte list) rest2)`)));
    (* cons, nil *)
    STRIP_TAC THEN
    SUBGOAL_THEN `(R0b:byte list) = []` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `tls_wire_in P c ss ms sn ([]:tls_rec list) R0b` THEN
      REWRITE_TAC[TLS_WIRE_IN_NIL2]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[APPEND]) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `APPEND (R0a:byte list) rest1 = (rest2:byte list)`
      then SUBST_ALL_TAC (SYM th) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      CONTR_TAC(MP (NOT_ELIM (SPEC `rest1:byte list`
                  (MATCH_MP TLS_WIRE_IN_CONS_NOT_INCOMPLETE th)))
                (ASSUME `tls_rec_incomplete (APPEND (R0a:byte list) rest1)`)));
    (* cons, cons *)
    STRIP_TAC THEN
    MP_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:byte` (X_CHOOSE_THEN `d:byte list`
      (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))) THEN
    MP_TAC(SPEC `h2:tls_rec` (cases "tls_rec")) THEN
    DISCH_THEN(X_CHOOSE_THEN `t4:byte` (X_CHOOSE_THEN `d4:byte list`
      (X_CHOOSE_THEN `p4:bool` SUBST_ALL_TAC))) THEN
    FIRST_ASSUM(fun wA -> FIRST_ASSUM(fun wB -> FIRST_ASSUM(fun eq ->
      MP_TAC(MATCH_MP TLS_WIRE_IN_HEAD_UNIQ (end_itlist CONJ [wA; wB; eq])))))
        THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `R1:byte list`
          (X_CHOOSE_THEN `R2:byte list` (X_CHOOSE_THEN `sn2:num`
            STRIP_ASSUME_TAC))))))) THEN
    SUBGOAL_THEN `(t:tls_rec list) = t2 /\ (R1:byte list) = R2`
      STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun ih ->
        MP_TAC(SPECL [`t2:tls_rec list`; `P:tls_prims`; `c:int16`;
                      `ss:byte list`; `ms:(byte list)list`; `sn2:num`;
                      `R1:byte list`; `R2:byte list`;
                      `rest1:byte list`; `rest2:byte list`] ih)) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
        THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* ===================================================================== *)
(* 3. A.2: a trace has received the client Finished iff it ends in       *)
(*    CONNECTED; two views of the same bytes receive the same            *)
(*    messages                                                           *)
(* ===================================================================== *)

let TLS_SH_EVENT_NOT_FIN = prove
 (`!x. ~(tls_server_hello_event x = SOME RecvFinished)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_hello_event; option_DISTINCT] THEN
  MATCH_MP_TAC tls_server_hello_INDUCT THEN
  REWRITE_TAC[tls_server_hello_event] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let TLS_EE_EVENT_NOT_FIN = prove
 (`!x. ~(tls_server_ee_event x = SOME RecvFinished)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_ee_event; option_DISTINCT;
              option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let TLS_EVENT_OF_SENT_NOT_FIN = prove
 (`!m. ~(tls_server_event_of F m = SOME RecvFinished)`,
  GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`xo:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_server_handshake_event;
              option_DISTINCT] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; TLS_SERVER_EVENT_DISTINCT;
              TLS_SH_EVENT_NOT_FIN; TLS_EE_EVENT_NOT_FIN]);;

let TLS_EVENT_OF_RECV_FIN_B = prove
 (`!b m. tls_server_event_of b m = SOME RecvFinished ==> b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[TLS_EVENT_OF_SENT_NOT_FIN]);;

let TLS_STEP_INTO_CONN = prove
 (`!s e. tls_server_step s e S_CONNECTED ==> e = RecvFinished`,
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; tls_server_finished; tls_server_flight2;
              TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  MESON_TAC[]);;
let TLS_STEP_FIN = prove
 (`!s s1. tls_server_step s RecvFinished s1 ==> s1 = S_CONNECTED`,
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; tls_server_finished; tls_server_flight2;
              TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  MESON_TAC[]);;

let TLS_OPT_MAP_HS2 = prove
 (`!y (r:tls_server_record_event).
     tls_opt_map HandshakeEvent y = SOME r
     ==> ?e. y = SOME e /\ r = HandshakeEvent e`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_opt_map; option_DISTINCT; option_INJ] THEN
  MESON_TAC[]);;

let TLS_RUN_FINISHED_TRACE = prove
 (`!tr rs s s'.
     MAP tls_ev_event tr = MAP SOME rs /\
     tls_server_run s (tls_server_handshake_events rs) s'
     ==> (EX (\m. tls_server_event_of T m = SOME RecvFinished)
             (tls_ev_recv_msgs tr) ==> s' = S_CONNECTED) /\
         (~(s = S_CONNECTED) /\ s' = S_CONNECTED
          ==> EX (\m. tls_server_event_of T m = SOME RecvFinished)
                 (tls_ev_recv_msgs tr))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_server_handshake_events; ITLIST;
                TLS_SERVER_RUN_CLAUSES; tls_ev_recv_msgs; EX] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)) THENL
   [(* a message *)
    FIRST_X_ASSUM(fun th ->
      STRIP_ASSUME_TAC(MATCH_MP TLS_OPT_MAP_HS2
                         (REWRITE_RULE[tls_ev_event] th))) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `(h':tls_server_record_event) = HandshakeEvent e`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TLS_HEVS_CONS; tls_server_record_handshake;
                                APPEND; TLS_SERVER_RUN_CLAUSES]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_exists (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(fun ih ->
      MP_TAC(SPECL [`t':tls_server_record_event list`;
                    `s1:tls_server_state`; `s':tls_server_state`] ih)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `tls_server_event_of b m = SOME e` THEN
    REWRITE_TAC[tls_ev_recv_msgs] THEN BOOL_CASES_TAC `b:bool` THEN
    REWRITE_TAC[EX] THEN DISCH_TAC THENL
     [(* received *)
      CONJ_TAC THENL
       [DISCH_THEN(DISJ_CASES_THEN2
          (fun fin ->
            SUBGOAL_THEN `e = RecvFinished` SUBST_ALL_TAC THENL
             [ACCEPT_TAC(REWRITE_RULE[option_INJ]
                (TRANS (SYM(ASSUME `tls_server_event_of true m = SOME e`))
                       fin));
              ALL_TAC] THEN
            FIRST_X_ASSUM(fun th ->
              if concl th = `tls_server_step s RecvFinished s1`
              then MP_TAC(MATCH_MP TLS_STEP_FIN th) else NO_TAC) THEN
            DISCH_THEN SUBST_ALL_TAC THEN
            RULE_ASSUM_TAC(REWRITE_RULE[TLS_SERVER_RUN_CONNECTED]) THEN
            FIRST_ASSUM(fun th ->
              if is_conj (concl th) then ACCEPT_TAC(CONJUNCT2 th)
              else NO_TAC))
          (fun ex -> FIRST_ASSUM(ACCEPT_TAC o C MP ex)));
        STRIP_TAC THEN
        ASM_CASES_TAC `s1 = S_CONNECTED` THENL
         [FIRST_X_ASSUM(fun th ->
            if concl th = `(s1:tls_server_state) = S_CONNECTED`
            then SUBST_ALL_TAC th else NO_TAC) THEN
          DISJ1_TAC THEN
          FIRST_X_ASSUM(fun th ->
            if concl th = `tls_server_step s e S_CONNECTED`
            then MP_TAC(MATCH_MP TLS_STEP_INTO_CONN th) else NO_TAC) THEN
          DISCH_THEN SUBST_ALL_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISJ2_TAC THEN FIRST_ASSUM(fun ih ->
            ACCEPT_TAC(MP ih (CONJ (ASSUME `~(s1 = S_CONNECTED)`)
                                   (ASSUME `(s':tls_server_state) =
                                     S_CONNECTED`))))]];
      (* sent *)
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        STRIP_TAC THEN
        ASM_CASES_TAC `s1 = S_CONNECTED` THENL
         [FIRST_X_ASSUM(fun th ->
            if concl th = `(s1:tls_server_state) = S_CONNECTED`
            then SUBST_ALL_TAC th else NO_TAC) THEN
          FIRST_X_ASSUM(fun th ->
            if concl th = `tls_server_step s e S_CONNECTED`
            then MP_TAC(MATCH_MP TLS_STEP_INTO_CONN th) else NO_TAC) THEN
          DISCH_THEN SUBST_ALL_TAC THEN
          FIRST_X_ASSUM(fun th ->
            if concl th = `tls_server_event_of false m = SOME RecvFinished`
            then MP_TAC th else NO_TAC) THEN
          REWRITE_TAC[TLS_EVENT_OF_SENT_NOT_FIN];
          FIRST_ASSUM(fun ih ->
            ACCEPT_TAC(MP ih (CONJ (ASSUME `~(s1 = S_CONNECTED)`)
                                   (ASSUME `(s':tls_server_state) =
                                     S_CONNECTED`))))]]];
    (* a change_cipher_spec record *)
    FIRST_X_ASSUM(fun th ->
      if concl th = `tls_ev_event (EvCcs b) = SOME
        (h':tls_server_record_event)`
      then MP_TAC th else NO_TAC) THEN
    BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[tls_ev_event; option_INJ] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TLS_HEVS_CONS; tls_server_record_handshake;
                                APPEND]) THEN
    FIRST_X_ASSUM(fun ih ->
      MP_TAC(SPECL [`t':tls_server_record_event list`; `s:tls_server_state`;
                    `s':tls_server_state`] ih)) THEN
    (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[tls_ev_recv_msgs]]);;

let TLS_VIEWS_RECV_EQ = prove
 (`!P cfg ss tr1 ri1 ro1 R rest1 S1 st1 part1 tr2 ri2 ro2 rest2 S2 st2 part2.
     tls_srv_view P cfg ss tr1 ri1 ro1 R rest1 S1 [] st1 part1 /\
     tls_srv_view P cfg ss tr2 ri2 ro2 R rest2 S2 [] st2 part2 /\
     tls_rec_incomplete rest1 /\ tls_rec_incomplete rest2 /\
     tls_sh_prefix (tls_ev_msgs tr2) = tls_sh_prefix (tls_ev_msgs tr1) /\
     tls_ms_suite (tls_ev_msgs tr2) = tls_ms_suite (tls_ev_msgs tr1)
     ==> tls_ev_recv_msgs tr1 = tls_ev_recv_msgs tr2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `R0a:byte list` (X_CHOOSE_THEN `hba:byte list`
       STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `R0b:byte list` (X_CHOOSE_THEN `hbb:byte list`
         STRIP_ASSUME_TAC))
      STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `tls_wire_in P (tls_ms_suite (tls_ev_msgs tr2)) ss
                     (tls_sh_prefix (tls_ev_msgs tr2)) 0 ri2 R0b`
    then ASSUME_TAC(REWRITE_RULE
      [ASSUME `tls_sh_prefix (tls_ev_msgs tr2) =
               tls_sh_prefix (tls_ev_msgs tr1)`;
       ASSUME `tls_ms_suite (tls_ev_msgs tr2) =
               tls_ms_suite (tls_ev_msgs tr1)`] th)
    else NO_TAC) THEN
  MP_TAC(SPECL [`ri1:tls_rec list`; `ri2:tls_rec list`; `P:tls_prims`;
                `tls_ms_suite (tls_ev_msgs tr1)`; `ss:byte list`;
                `tls_sh_prefix (tls_ev_msgs tr1)`; `0`; `R0a:byte list`;
                `R0b:byte list`; `rest1:byte list`; `rest2:byte list`]
               TLS_WIRE_IN_UNIQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ACCEPT_TAC(TRANS (SYM(ASSUME `(R:byte list) = APPEND R0a rest1`))
                            (ASSUME `(R:byte list) = APPEND R0b rest2`))];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC) THEN
  ASSUME_TAC(MATCH_MP TLS_TRACE_CMSG
               (ASSUME `tls_srv_trace P cfg ss tr1 st1`)) THEN
  ASSUME_TAC(MATCH_MP TLS_TRACE_CMSG
               (ASSUME `tls_srv_trace P cfg ss tr2 st2`)) THEN
  SUBGOAL_THEN `ITLIST APPEND (tls_ev_recv_msgs tr1) (hba:byte list) =
                ITLIST APPEND (tls_ev_recv_msgs tr2) hbb` ASSUME_TAC THENL
   [MP_TAC(TRANS (SYM(ASSUME `tls_in_hs ri1 =
                APPEND (ITLIST APPEND (tls_ev_recv_msgs tr1) [])
                       (APPEND [] hba)`))
                 (ASSUME `tls_in_hs ri1 =
                APPEND (ITLIST APPEND (tls_ev_recv_msgs tr2) [])
                       (APPEND [] hbb)`)) THEN
    REWRITE_TAC[APPEND] THEN
    DISCH_THEN(fun eq ->
      ACCEPT_TAC(TRANS (TRANS (SPECL [`tls_ev_recv_msgs tr1`; `hba:byte list`]
                                     TLS_ITLIST_APPEND_SHIFT) eq)
                       (SYM(SPECL [`tls_ev_recv_msgs tr2`; `hbb:byte list`]
                                  TLS_ITLIST_APPEND_SHIFT))));
    ALL_TAC] THEN
  MP_TAC(SPECL [`tls_ev_recv_msgs tr1`; `tls_ev_recv_msgs tr2`;
                `hba:byte list`; `hbb:byte list`] TLS_MSGS_UNIQUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* ===================================================================== *)
(* 4. C1, read side                                                      *)
(* ===================================================================== *)

let TLS_VIEW_TRACE = prove
 (`!P cfg ss tr ri ro R rest S pend st part.
     tls_srv_view P cfg ss tr ri ro R rest S pend st part
     ==> tls_srv_trace P cfg ss tr st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN MESON_TAC[]);;

let TLS_TRACE_FINISHED = prove
 (`!P cfg ss tr st.
     tls_srv_trace P cfg ss tr st
     ==> (st = S_CONNECTED <=>
          EX (\m. tls_server_event_of T m = SOME RecvFinished)
             (tls_ev_recv_msgs tr))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs:tls_server_record_event list`;
                `S_START`; `st:tls_server_state`] TLS_RUN_FINISHED_TRACE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT] THEN MESON_TAC[]);;

let TLS_STEP_BR_POST = prove
 (`!P cfg fr fw g g'.
     tls_step P cfg fr fw g g' OcBlockedRead
     ==> tls_g_fl g' = [] /\
         (?st. tls_inv_st P cfg g' st /\ tls_srv_waits st)`,
  REWRITE_TAC[tls_step; tls_oc_post] THEN MESON_TAC[]);;

let TLS_C1_READ = prove(TLS_C1_READ_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [stp; v2; i2; sh; su] ->
        let rall = CONJUNCT1 (MATCH_MP TLS_C1_READ_ALL stp) in
        let (flnil, exst) = CONJ_PAIR (MATCH_MP TLS_STEP_BR_POST stp) in
        MP_TAC exst THEN
        DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
          (fun both ->
              let (inv, waits) = CONJ_PAIR both in
              let inv' = REWRITE_RULE[tls_inv_st; flnil; APPEND_NIL; rall]
                                     inv in
              let (v1, i1) = CONJ_PAIR inv' in
              let eq = MATCH_MP TLS_VIEWS_RECV_EQ
                         (end_itlist CONJ [v1; v2; i1; i2; sh; su]) in
              let f1 = MATCH_MP TLS_TRACE_FINISHED
                         (MATCH_MP TLS_VIEW_TRACE v1)
              and f2 = MATCH_MP TLS_TRACE_FINISHED
                         (MATCH_MP TLS_VIEW_TRACE v2) in
              let ex2 = EQ_MP f2 (REFL `S_CONNECTED`) in
              let ex1 = REWRITE_RULE[SYM eq] ex2 in
              let stc = EQ_MP (SYM f1) ex1 in
              MP_TAC waits THEN
              REWRITE_TAC[tls_srv_waits; stc; TLS_SERVER_STATE_DISTINCT]))
    | _ -> failwith "TLS_C1_READ: shape"));;

(* ===================================================================== *)
(* 5. A complete handshake: the records of a legal trace that ends in    *)
(*    CONNECTED are in the windows of RFC 8446, 5 and D.4                *)
(* ===================================================================== *)

let tls_srv_pre_fin = new_definition
 `tls_srv_pre_fin (s:tls_server_state) <=>
    s = S_START \/ s = S_RECVD_CH \/ s = S_SENT_SH \/
    (?e. s = S_SENT_EE e) \/ (?e. s = S_SENT_CR e) \/
    (?e r. s = S_SENT_CERT e r) \/ (?e r. s = S_SENT_CV e r)`;;

let TLS_PRE_FIN_NOT_CONN = prove
 (`!s. tls_srv_pre_fin s ==> ~(s = S_CONNECTED)`,
  GEN_TAC THEN REWRITE_TAC[tls_srv_pre_fin] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[TLS_SERVER_STATE_DISTINCT]);;

let TLS_STEP_PRE = prove
 (`!s e s1. tls_srv_pre_fin s /\ tls_server_step s e s1 /\
            ~(e = SendFinished)
            ==> tls_srv_pre_fin s1`,
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[tls_srv_pre_fin; TLS_SERVER_STEP_FROM;
              TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  MESON_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE]);;

let TLS_RUN_CONN_HAS_FIN = prove
 (`!es s. tls_server_run s es S_CONNECTED /\ ~(s = S_CONNECTED)
          ==> MEM RecvFinished es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; MEM] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `s:tls_server_state` THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  ASM_CASES_TAC `s1 = S_CONNECTED` THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `(s1:tls_server_state) = S_CONNECTED`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    DISJ1_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `tls_server_step s h S_CONNECTED`
      then ACCEPT_TAC(SYM(MATCH_MP TLS_STEP_INTO_CONN th)) else NO_TAC);
    DISJ2_TAC THEN FIRST_X_ASSUM(fun ih ->
      MP_TAC(SPEC `s1:tls_server_state` ih)) THEN
    ASM_REWRITE_TAC[]]);;

(* The change_cipher_spec records of a complete handshake: those of the     *)
(* trace are in the windows of tls13_server.ml (every one has the client's   *)
(* Finished still to come), because the run ends in CONNECTED.              *)

let TLS_CCS_WINDOW_RUN = prove
 (`!rs s seen sfin cfin.
     tls_srv_ccs_ok seen sfin cfin rs /\
     tls_server_run s (tls_server_handshake_events rs) S_CONNECTED /\
     (~sfin ==> tls_srv_pre_fin s) /\ (~cfin ==> ~(s = S_CONNECTED))
     ==> tls_server_ccs_window seen rs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_server_ccs_window]; ALL_TAC] THEN
  X_GEN_TAC `s:tls_server_state` THEN X_GEN_TAC `seen:bool` THEN
  X_GEN_TAC `sfin:bool` THEN X_GEN_TAC `cfin:bool` THEN
  STRUCT_CASES_TAC(SPEC `h:tls_server_record_event`
                        (cases "tls_server_record_event")) THENL
   [REWRITE_TAC[tls_srv_ccs_ok; tls_server_ccs_window;
                TLS_SERVER_RECORD_EVENT_DISTINCT;
                TLS_SERVER_RECORD_EVENT_INJECTIVE; TLS_HEVS_CONS;
                tls_server_record_handshake; APPEND;
                TLS_SERVER_RUN_CLAUSES] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun ih ->
      MP_TAC(SPECL [`s':tls_server_state`;
                    `(seen \/ a = RecvClientHello):bool`;
                    `(sfin \/ a = SendFinished):bool`;
                    `(cfin \/ a = RecvFinished):bool`] ih)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN
        MATCH_MP_TAC TLS_STEP_PRE THEN EXISTS_TAC `s:tls_server_state` THEN
        EXISTS_TAC `a:tls_server_event` THEN
        ASM_MESON_TAC[];
        DISCH_TAC THEN DISCH_TAC THEN
        ASM_MESON_TAC[TLS_STEP_INTO_CONN]];
      DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[tls_srv_ccs_ok; tls_server_ccs_window;
                TLS_SERVER_RECORD_EVENT_DISTINCT;
                TLS_SERVER_RECORD_EVENT_INJECTIVE; TLS_HEVS_CONS;
                tls_server_record_handshake; APPEND] THEN
    STRIP_TAC THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC TLS_HEVS_MEM THEN
        MATCH_MP_TAC TLS_RUN_CONN_HAS_FIN THEN
        EXISTS_TAC `s:tls_server_state` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          ASM_MESON_TAC[TLS_PRE_FIN_NOT_CONN]]];
      FIRST_X_ASSUM(fun ih ->
        MP_TAC(SPECL [`s:tls_server_state`; `seen:bool`; `sfin:bool`;
                      `cfin:bool`] ih)) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
        THEN
      DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[tls_srv_ccs_ok; tls_server_ccs_window;
                TLS_SERVER_RECORD_EVENT_DISTINCT;
                TLS_SERVER_RECORD_EVENT_INJECTIVE; TLS_HEVS_CONS;
                tls_server_record_handshake; APPEND] THEN
    STRIP_TAC THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC TLS_HEVS_MEM THEN
        MATCH_MP_TAC TLS_RUN_CONN_HAS_FIN THEN
        EXISTS_TAC `s:tls_server_state` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          ASM_MESON_TAC[]]];
      FIRST_X_ASSUM(fun ih ->
        MP_TAC(SPECL [`s:tls_server_state`; `seen:bool`; `sfin:bool`;
                      `cfin:bool`] ih)) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
        THEN
      DISCH_THEN ACCEPT_TAC]]);;

let TLS_CCS_FIRST_RUN = prove
 (`!rs s. tls_server_run s (tls_server_handshake_events rs) S_CONNECTED /\
          (s = S_START \/ s = S_RECVD_CH) /\ tls_srv_ccs_first rs
          ==> tls_server_ccs_first rs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST;
                TLS_SERVER_RUN_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[TLS_SERVER_STATE_DISTINCT];
    ALL_TAC] THEN
  X_GEN_TAC `s:tls_server_state` THEN
  STRUCT_CASES_TAC(SPEC `h:tls_server_record_event`
                        (cases "tls_server_record_event")) THENL
   [REWRITE_TAC[tls_srv_ccs_first; tls_server_ccs_first;
                TLS_SERVER_RECORD_EVENT_INJECTIVE; TLS_HEVS_CONS;
                tls_server_record_handshake; APPEND;
                TLS_SERVER_RUN_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_CASES_TAC `a = SendServerHello \/ a = SendHelloRetryRequest` THENL
     [SUBGOAL_THEN `~(t:tls_server_record_event list = [])` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(fun th ->
          if concl th = `tls_server_run s1 (tls_server_handshake_events [])
                           S_CONNECTED`
          then MP_TAC th else NO_TAC) THEN
        REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST;
                    TLS_SERVER_RUN_CLAUSES] THEN
        DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
        FIRST_X_ASSUM(fun th ->
          if concl th = `tls_server_step s a S_CONNECTED`
          then MP_TAC(MATCH_MP TLS_STEP_INTO_CONN th) else NO_TAC) THEN
        ASM_MESON_TAC[TLS_SERVER_EVENT_DISTINCT];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if is_cond (concl th)
        then ASSUME_TAC(REWRITE_RULE[ASSUME `a = SendServerHello \/
                                             a = SendHelloRetryRequest`] th)
        else NO_TAC) THEN
      REWRITE_TAC[ASSUME `a = SendServerHello \/ a = SendHelloRetryRequest`]
        THEN
      ASM_MESON_TAC[];
      FIRST_X_ASSUM(fun th ->
        if is_cond (concl th)
        then ASSUME_TAC(REWRITE_RULE[ASSUME `~(a = SendServerHello \/
                                              a = SendHelloRetryRequest)`] th)
        else NO_TAC) THEN
      REWRITE_TAC[ASSUME `~(a = SendServerHello \/
                            a = SendHelloRetryRequest)`] THEN
      FIRST_X_ASSUM(fun ih ->
        if is_forall (concl ih) then MP_TAC(SPEC `s1:tls_server_state` ih)
        else NO_TAC) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_X_ASSUM(fun th ->
            if concl th = `(s = S_START) \/ (s = S_RECVD_CH)`
            then DISJ_CASES_THEN SUBST_ALL_TAC th else NO_TAC) THEN
          FIRST_X_ASSUM(fun th ->
            if is_comb (concl th) &&
               rator (concl th) = `tls_server_step S_START a`
            then MP_TAC th else
            if is_comb (concl th) &&
               rator (concl th) = `tls_server_step S_RECVD_CH a`
            then MP_TAC th else NO_TAC) THEN
          REWRITE_TAC[TLS_SERVER_STEP_FROM] THEN
          ASM_MESON_TAC[TLS_SERVER_STATE_DISTINCT];
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC]];
    REWRITE_TAC[tls_srv_ccs_first; tls_server_ccs_first;
                TLS_SERVER_RECORD_EVENT_DISTINCT; TLS_HEVS_CONS;
                tls_server_record_handshake; APPEND] THEN
    FIRST_X_ASSUM(MATCH_ACCEPT_TAC o SPEC `s:tls_server_state`);
    REWRITE_TAC[tls_srv_ccs_first; tls_server_ccs_first;
                TLS_SERVER_RECORD_EVENT_DISTINCT; TLS_HEVS_CONS;
                tls_server_record_handshake; APPEND] THEN
    FIRST_X_ASSUM(MATCH_ACCEPT_TAC o SPEC `s:tls_server_state`)]);;

let TLS_SRV_COMPLETE_HANDSHAKE = prove(TLS_SRV_COMPLETE_HANDSHAKE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC))
    ASSUME_TAC) THEN
  EXISTS_TAC `rs:tls_server_record_event list` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[tls_server_handshake_records; tls_server_handshake] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`rs:tls_server_record_event list`; `S_START`;
                  `F`; `F`; `F`] TLS_CCS_WINDOW_RUN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             REWRITE_TAC[tls_srv_pre_fin; TLS_SERVER_STATE_DISTINCT]];
      DISCH_THEN ACCEPT_TAC];
    DISCH_TAC THEN
    MP_TAC(SPECL [`rs:tls_server_record_event list`; `S_START`]
                 TLS_CCS_FIRST_RUN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISJ1_TAC THEN MATCH_ACCEPT_TAC EQ_REFL;
        FIRST_X_ASSUM(fun th ->
          if is_imp (concl th) then MATCH_MP_TAC th else NO_TAC) THEN
        FIRST_ASSUM(fun th ->
          if is_eq (concl th) && is_var (lhand (concl th))
             && lhand (concl th) = `compat:bool`
          then ACCEPT_TAC(EQ_MP th (ASSUME `compat:bool`))
          else NO_TAC)];
      DISCH_THEN ACCEPT_TAC]]);;

Printf.printf "SANITY137 done\n%!";;
