(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_key_share_recv_spec.ml. The NULL      *)
(* tests, fewer than 2 bytes and a wrong length of the vector are single     *)
(* paths. With the bytes after the length decomposed as the well-formed      *)
(* entries es followed by a rest t (S2N_KS_RECV_DECOMPOSE), an empty vector  *)
(* (case A) gives the checks of a HelloRetryRequest, a malformed first entry *)
(* (case B) an error, and otherwise (case C) the lookups of the preferences  *)
(* fail at the first entry (C1) or the main loop runs over es (C2, with      *)
(* ENSURES_WHILE_UP_TAC). An iteration reads the entry i and the ECC         *)
(* preferences (B1), searches the curves (B2) and then the hybrid groups;    *)
(* the searches are loops from head to head (S2N_KS_RECV_WHILE) up to the    *)
(* first index of the spec (m1, m2), unrolled for the indices (at most 4),   *)
(* and the parsing of a share is simulated once for the symbolic index. The  *)
(* facts of the tables are one predicate (s2n_ks_recv_tables) that the frame *)
(* keeps (KEEP_TAC), instantiated at the indices of a path. The copy of the  *)
(* 104 bytes of the new KEM group parameters goes through 128-bit words. The *)
(* exit of the loop is the end of the vector (the checks of a                *)
(* HelloRetryRequest) or the malformed rest t.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* Lists and the decoders: sublists, the decoder of an entry unfolded, the   *)
(* decomposition of the bytes of the vector into the well-formed entries es  *)
(* and a rest t that is empty or malformed (unique), and the decoder of the  *)
(* function in those terms (S2N_KS_RECV_SHARES).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_KS_RECV_SUB_LIST_APPEND_LEFT = prove
 (`!(l1:A list) l2 k m.
     k + m <= LENGTH l1 ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k,m) l1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC; CONS_11] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_KS_RECV_SPLIT3 = prove
 (`!(l:A list) k m.
     k + m <= LENGTH l
     ==> l = APPEND (SUB_LIST(0,k) l)
                    (APPEND (SUB_LIST(k,m) l)
                            (SUB_LIST(k + m,LENGTH l - (k + m)) l))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUB_LIST_LENGTH] THEN
  SUBGOAL_THEN `LENGTH(l:A list) = k + (m + (LENGTH l - (k + m)))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES]);;

let S2N_KS_RECV_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n k m.
     k + m <= n /\ j + n <= LENGTH l
     ==> SUB_LIST(k,m) (SUB_LIST(j,n) l) = SUB_LIST(j + k,m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `j:num`; `n:num`] S2N_KS_RECV_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,j) (l:A list)) = j /\
                LENGTH(SUB_LIST(j,n) (l:A list)) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o
    LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[S2N_KS_RECV_SUB_LIST_APPEND_RIGHT] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_KS_RECV_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[]);;

(* The entry decoder unfolded *)
let S2N_KS_RECV_ENTRY = prove
 (`!t. s2n_get_key_share_gcc13_O2 t =
       if LENGTH t < 4 \/ LENGTH t < 4 + tls_num(SUB_LIST(2,2) t) then NONE
       else SOME((word(tls_num(SUB_LIST(0,2) t)),
                  SUB_LIST(4,tls_num(SUB_LIST(2,2) t)) t),
                 SUB_LIST(4 + tls_num(SUB_LIST(2,2) t),
                          LENGTH t - (4 + tls_num(SUB_LIST(2,2) t))) t)`,
  let sub_tac =
    W(MP_TAC o PART_MATCH (lhand o rand) S2N_KS_RECV_SUB_LIST_SUB_LIST o
      lhand o snd) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    ASM_ARITH_TAC in
  GEN_TAC THEN
  REWRITE_TAC[s2n_get_key_share_gcc13_O2; tls_get_u16; tls_get_vector;
              tls_get_uint; tls_get_bytes] THEN
  ASM_CASES_TAC `LENGTH(t:byte list) < 2` THENL
   [ASM_REWRITE_TAC[GSYM NOT_LT; tls_bind] THEN
    ASM_SIMP_TAC[ARITH_RULE `l < 2 ==> l < 4`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM NOT_LT; tls_bind; LENGTH_SUB_LIST] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 2) ==> MIN (l - 2) (l - 2) = l - 2`] THEN
  ASM_CASES_TAC `LENGTH(t:byte list) < 4` THENL
   [ASM_SIMP_TAC[ARITH_RULE `~(l < 2) /\ l < 4 ==> l - 2 < 2`; tls_bind];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 4) ==> ~(l - 2 < 2)`; tls_bind] THEN
  SUBGOAL_THEN
   `SUB_LIST(0,2) (SUB_LIST(2,LENGTH t - 2) t) = SUB_LIST(2,2) (t:byte list) /\
    SUB_LIST(2,LENGTH t - 2 - 2) (SUB_LIST(2,LENGTH t - 2) t) =
    SUB_LIST(4,LENGTH t - 4) (t:byte list)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN sub_tac; ALL_TAC] THEN
  ABBREV_TAC `m = tls_num(SUB_LIST(2,2) (t:byte list))` THEN
  SUBGOAL_THEN `m <= 2 EXP 16 - 1` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MP_TAC(ISPEC `SUB_LIST(2,2) (t:byte list)` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(l < 4) ==> MIN 2 (l - 2) = 2`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= 2 EXP 16 - 1 ==> ~(2 EXP 16 - 1 < m)`; LT;
               LENGTH_SUB_LIST] THEN
  REWRITE_TAC[MIN] THEN REWRITE_TAC[LE_REFL] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 4) ==> (l - 4 < m <=> l < 4 + m)`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[tls_bind] THEN
  SUBGOAL_THEN
   `SUB_LIST(0,m) (SUB_LIST(4,LENGTH t - 4) t) = SUB_LIST(4,m) (t:byte list) /\
    SUB_LIST(m,LENGTH t - 4 - m) (SUB_LIST(4,LENGTH t - 4) t) =
    SUB_LIST(4 + m,LENGTH t - (4 + m)) (t:byte list)`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN sub_tac);;

let S2N_KS_RECV_DEC =
  REWRITE_RULE[tls_decodes] S2N_GET_KEY_SHARE_GCC13_O2_DECODES;;

let S2N_KS_RECV_ENC_LENGTH = prove
 (`!e. 4 <= LENGTH(tls_key_share_entry e)`,
  REWRITE_TAC[FORALL_PAIR_THM; tls_key_share_entry; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_KS_RECV_SOME = prove
 (`!opt:(A#B)option. ~(opt = NONE) ==> ?x r. opt = SOME(x,r)`,
  MESON_TAC[cases "option"; PAIR]);;

let S2N_KS_RECV_DECOMPOSE = prove
 (`!c:byte list. ?es t. c = APPEND (tls_list tls_key_share_entry es) t /\
                        ALL s2n_key_share_wf_gcc13_O2 es /\
                        (t = [] \/ s2n_get_key_share_gcc13_O2 t = NONE)`,
  SUBGOAL_THEN
   `!n (c:byte list).
      LENGTH c < n
      ==> ?es t. c = APPEND (tls_list tls_key_share_entry es) t /\
                 ALL s2n_key_share_wf_gcc13_O2 es /\
                 (t = [] \/ s2n_get_key_share_gcc13_O2 t = NONE)`
   (fun th -> GEN_TAC THEN MATCH_MP_TAC th THEN
              EXISTS_TAC `SUC(LENGTH(c:byte list))` THEN ARITH_TAC) THEN
  INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 LT] THEN
  X_GEN_TAC `c:byte list` THEN DISCH_TAC THEN
  ASM_CASES_TAC `s2n_get_key_share_gcc13_O2 c = NONE` THENL
   [MAP_EVERY EXISTS_TAC [`[]:(int16#byte list)list`; `c:byte list`] THEN
    ASM_REWRITE_TAC[TLS_LIST_CLAUSES; APPEND; ALL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:int16#byte list`
    (X_CHOOSE_THEN `r:byte list` MP_TAC) o MATCH_MP S2N_KS_RECV_SOME) THEN
  REWRITE_TAC[S2N_KS_RECV_DEC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:byte list`) THEN ANTS_TAC THENL
   [MP_TAC(ISPEC `x:int16#byte list` S2N_KS_RECV_ENC_LENGTH) THEN
    UNDISCH_TAC `LENGTH(c:byte list) < SUC n` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`es:(int16#byte list)list`; `t:byte list`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`CONS (x:int16#byte list) es`; `t:byte list`] THEN
  ASM_REWRITE_TAC[TLS_LIST_CLAUSES; ALL; GSYM APPEND_ASSOC]);;

let S2N_KS_RECV_DEC_ENTRY = prove
 (`!h r. s2n_key_share_wf_gcc13_O2 h
         ==> s2n_get_key_share_gcc13_O2 (APPEND (tls_key_share_entry h) r) =
             SOME(h,r)`,
  MESON_TAC[S2N_KS_RECV_DEC]);;

let S2N_KS_RECV_NOT_MALFORMED = prove
 (`!h r. s2n_key_share_wf_gcc13_O2 h
         ==> ~(APPEND (tls_key_share_entry h) r = []) /\
             ~(s2n_get_key_share_gcc13_O2 (APPEND (tls_key_share_entry h) r) =
               NONE)`,
  REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `APPEND (tls_key_share_entry h) (r:byte list) = []` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_APPEND] THEN
    MP_TAC(ISPEC `h:int16#byte list` S2N_KS_RECV_ENC_LENGTH) THEN ARITH_TAC;
    MP_TAC(ISPECL [`APPEND (tls_key_share_entry h) (r:byte list)`;
                   `h:int16#byte list`; `r:byte list`] S2N_KS_RECV_DEC) THEN
    ASM_REWRITE_TAC[option_DISTINCT]]);;

let S2N_KS_RECV_UNIQUE = prove
 (`!es1 t1 es2 t2.
     APPEND (tls_list tls_key_share_entry es1) t1 =
     APPEND (tls_list tls_key_share_entry es2) t2 /\
     ALL s2n_key_share_wf_gcc13_O2 es1 /\ ALL s2n_key_share_wf_gcc13_O2 es2 /\
     (t1 = [] \/ s2n_get_key_share_gcc13_O2 t1 = NONE) /\
     (t2 = [] \/ s2n_get_key_share_gcc13_O2 t2 = NONE)
     ==> es1 = es2 /\ t1 = t2`,
  let split =
    REWRITE_TAC[TAUT `~(a /\ (b /\ c) /\ d /\ e) <=>
                      a ==> b ==> c ==> ~d \/ ~e`] in
  LIST_INDUCT_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; APPEND; ALL; NOT_CONS_NIL;
              GSYM APPEND_ASSOC] THENL
   [MESON_TAC[];
    split THEN DISCH_THEN SUBST1_TAC THEN REPEAT DISCH_TAC THEN
    DISJ1_TAC THEN ASM_SIMP_TAC[S2N_KS_RECV_NOT_MALFORMED];
    split THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT DISCH_TAC THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[S2N_KS_RECV_NOT_MALFORMED];
    REWRITE_TAC[CONS_11] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    SUBGOAL_THEN `(h:int16#byte list) = h' /\
                  APPEND (tls_list tls_key_share_entry t) (t1:byte list) =
                  APPEND (tls_list tls_key_share_entry t') t2`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:int16#byte list`;
                     `APPEND (tls_list tls_key_share_entry t) (t1:byte list)`]
       S2N_KS_RECV_DEC_ENTRY) THEN
      MP_TAC(ISPECL [`h':int16#byte list`;
                     `APPEND (tls_list tls_key_share_entry t') (t2:byte list)`]
       S2N_KS_RECV_DEC_ENTRY) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        can (find_term ((=) `tls_key_share_entry`)) (lhs(concl th))
        then SUBST1_TAC th else failwith "") THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_KS_RECV_GET_LIST =
  let th = MP (ISPECL [`s2n_get_key_share_gcc13_O2`; `tls_key_share_entry`;
                       `s2n_key_share_wf_gcc13_O2`] TLS_GET_LIST)
    (CONJ S2N_GET_KEY_SHARE_GCC13_O2_DECODES
      (prove(`!x. s2n_key_share_wf_gcc13_O2 x
                  ==> ~(tls_key_share_entry x = [])`,
             GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
             MP_TAC(SPEC `x:int16#byte list` S2N_KS_RECV_ENC_LENGTH) THEN
             ARITH_TAC))) in
  GEN_ALL(REWRITE_RULE[LE_REFL]
   (SPECL [`LENGTH(c:byte list)`; `c:byte list`] th));;

let S2N_KS_RECV_VECTOR = prove
 (`!l. ~(LENGTH l < 2) /\ tls_num(SUB_LIST(0,2) l) = LENGTH l - 2
       ==> tls_get_vector 2 0 (2 EXP 16 - 1) l =
           SOME(SUB_LIST(2,LENGTH l - 2) l,[])`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_get_vector; tls_get_uint; tls_get_bytes; GSYM NOT_LT;
                  tls_bind; LENGTH_SUB_LIST] THEN
  MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
  ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 2) ==> MIN 2 (l - 0) = 2`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `l - 2 < 65536 ==> ~(65535 < l - 2)`; LT; MIN;
               LE_REFL; LT_REFL; SUB_REFL] THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; option_INJ; PAIR_EQ] THEN
  MATCH_MP_TAC SUB_LIST_REFL THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
  ARITH_TAC);;

let S2N_KS_RECV_SHARES = prove
 (`!l es t.
     ~(LENGTH l < 2) /\ tls_num(SUB_LIST(0,2) l) = LENGTH l - 2 /\
     SUB_LIST(2,LENGTH l - 2) l =
     APPEND (tls_list tls_key_share_entry es) t /\
     ALL s2n_key_share_wf_gcc13_O2 es /\
     (t = [] \/ s2n_get_key_share_gcc13_O2 t = NONE)
     ==> s2n_get_key_shares_gcc13_O2 l =
         if t = [] then SOME(es,[]) else NONE`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPEC `l:byte list` S2N_KS_RECV_VECTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `c = SUB_LIST(2,LENGTH l - 2) (l:byte list)` THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th =
    `c = APPEND (tls_list tls_key_share_entry es) (t:byte list)`)) THEN
  ASM_REWRITE_TAC[s2n_get_key_shares_gcc13_O2; tls_get_vector_of;
                  tls_bind] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `tls_get_list (LENGTH(c:byte list)) s2n_get_key_share_gcc13_O2 c =
      SOME(es,[])` (fun th -> REWRITE_TAC[th; tls_bind]) THEN
    REWRITE_TAC[S2N_KS_RECV_GET_LIST] THEN
    UNDISCH_TAC
     `APPEND (tls_list tls_key_share_entry es) (t:byte list) = c` THEN
    ASM_REWRITE_TAC[APPEND_NIL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tls_get_list (LENGTH(c:byte list)) s2n_get_key_share_gcc13_O2 c = NONE`
   (fun th -> REWRITE_TAC[th; tls_bind]) THEN
  ASM_CASES_TAC
   `tls_get_list (LENGTH(c:byte list)) s2n_get_key_share_gcc13_O2 c = NONE`
  THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `xs:(int16#byte list)list`
    (X_CHOOSE_THEN `r:byte list` MP_TAC) o MATCH_MP S2N_KS_RECV_SOME) THEN
  REWRITE_TAC[S2N_KS_RECV_GET_LIST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`es:(int16#byte list)list`; `t:byte list`;
                 `xs:(int16#byte list)list`; `[]:byte list`]
    S2N_KS_RECV_UNIQUE) THEN
  ASM_REWRITE_TAC[APPEND_NIL]);;

let S2N_KS_RECV_SHORT_NONE = prove
 (`!t. LENGTH t < 4 ==> s2n_get_key_share_gcc13_O2 t = NONE`,
  SIMP_TAC[S2N_KS_RECV_ENTRY]);;

let S2N_KS_RECV_OOD = prove
 (`!l es t.
     SUB_LIST(2,LENGTH l - 2) l =
     APPEND (tls_list tls_key_share_entry es) t /\
     ALL s2n_key_share_wf_gcc13_O2 es /\
     (t = [] \/ s2n_get_key_share_gcc13_O2 t = NONE)
     ==> (s2n_key_shares_out_of_data_gcc13_O2 l <=>
          ~(t = []) /\ LENGTH t < 4)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[s2n_key_shares_out_of_data_gcc13_O2] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`ks:(int16#byte list)list`; `t':byte list`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`es:(int16#byte list)list`; `t:byte list`;
                   `ks:(int16#byte list)list`; `t':byte list`]
      S2N_KS_RECV_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[S2N_KS_RECV_SHORT_NONE];
      DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`es:(int16#byte list)list`; `t:byte list`] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_KS_RECV_FIRST = prove
 (`!l es t.
     SUB_LIST(2,LENGTH l - 2) l =
     APPEND (tls_list tls_key_share_entry es) t /\
     ALL s2n_key_share_wf_gcc13_O2 es /\
     (t = [] \/ s2n_get_key_share_gcc13_O2 t = NONE)
     ==> (s2n_key_shares_first_gcc13_O2 l <=> ~(es = []))`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `es:(int16#byte list)list` list_CASES) THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; APPEND; NOT_CONS_NIL; ALL;
              GSYM APPEND_ASSOC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[s2n_key_shares_first_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_KS_RECV_SHORT_NONE; LENGTH; ARITH;
               S2N_KS_RECV_NOT_MALFORMED]);;

let S2N_KS_RECV_COUNT = prove
 (`!es. 4 * LENGTH es <= LENGTH(tls_list tls_key_share_entry es)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LE_REFL;
              MULT_CLAUSES] THEN
  MP_TAC(ISPEC `h:int16#byte list` S2N_KS_RECV_ENC_LENGTH) THEN
  POP_ASSUM MP_TAC THEN ARITH_TAC);;

let S2N_KS_RECV_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) xs ys.
     tls_list e (APPEND xs ys) = APPEND (tls_list e xs) (tls_list e ys)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_KS_RECV_SPLIT_EL = prove
 (`!(l:A list) i.
     i < LENGTH l
     ==> l = APPEND (SUB_LIST(0,i) l)
                    (CONS (EL i l) (SUB_LIST(i + 1,LENGTH l - (i + 1)) l))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV
   [GSYM(ISPECL [`l:A list`; `i:num`] SUB_LIST_TOPSPLIT)] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `LENGTH(l:A list) - i = 1 + (LENGTH l - (i + 1))`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; SUB_LIST_1] THEN
  ASM_REWRITE_TAC[APPEND]);;

let S2N_KS_RECV_SUB_LIST_SUC = prove
 (`!(l:A list) i.
     i < LENGTH l
     ==> SUB_LIST(0,i + 1) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES; SUB_LIST_1] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Byte lists in memory (as in s2n_client_supported_groups_recv_proof.ml),   *)
(* the 16-bit fields of an entry, the folds over the first i + 1 entries,    *)
(* and the bytes of the entry i and of the rest t in memory.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_KS_RECV_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_KS_RECV_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_KS_RECV_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_KS_RECV_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l1 = SUB_LIST(0,k) (l:byte list)` THEN
  ABBREV_TAC `l2 = SUB_LIST(k,m) (l:byte list)` THEN
  ABBREV_TAC `l3 = SUB_LIST(k + m,n - (k + m)) (l:byte list)` THEN
  SUBGOAL_THEN
   `LENGTH(l1:byte list) = k /\ LENGTH(l2:byte list) = m /\
    LENGTH(l3:byte list) = n - (k + m)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "l2"; "l3"] THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (a,n)) s = (l:byte list)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `n = LENGTH(l1:byte list) + LENGTH(APPEND l2 (l3:byte list))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KS_RECV_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_KS_RECV_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_KS_RECV_BYTEREVERSE = prove
 (`!(x:byte) (y:byte).
     val(word_bytereverse(word(val x + 256 * val y):int16)) =
     256 * val x + val y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word(val(x:byte) + 256 * val(y:byte)):int16 =
                word_join (y:byte) (x:byte)` SUBST1_TAC THENL
   [REWRITE_TAC[word_join; DIMINDEX_8] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_bytereverse(word_join (y:byte) (x:byte):int16) =
                word_join x y` SUBST1_TAC THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_8; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_KS_RECV_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_KS_RECV_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_KS_RECV_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_KS_RECV_BYTELIST_SUB th) THEN
    ASSUME_TAC(MATCH_MP S2N_KS_RECV_BYTELIST_LENGTH (CONJUNCT1 th))
    THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KS_RECV_LENGTH_EQ_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_KS_RECV_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; S2N_KS_RECV_BYTEREVERSE] THEN
  ARITH_TAC);;

(* The folds over the first i + 1 entries *)
let S2N_KS_RECV_CURVE_APPEND = prove
 (`!nc cp cid csz cslot pv xs ys cc.
     s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc (APPEND xs ys) =
     s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv
      (s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc xs) ys`,
  REPLICATE_TAC 6 GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_key_share_curve_gcc13_O2]);;

let S2N_KS_RECV_KEM_APPEND = prove
 (`!none nk kg ka kid kcv kkm kfirst kcs kpk kslot pv kv xs ys st.
     s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk
       kslot pv kv st (APPEND xs ys) =
     s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk
       kslot pv kv
      (s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk
         kslot pv kv st xs) ys`,
  REPLICATE_TAC 13 GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_key_share_kem_gcc13_O2]);;

let S2N_KS_RECV_SUB_LIST_EXACT = prove
 (`!(p:A list) l m. LENGTH p = m ==> SUB_LIST(0,m) (APPEND p l) = p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A list`; `l:A list`; `0`; `m:num`]
    S2N_KS_RECV_SUB_LIST_APPEND_LEFT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]);;

let S2N_KS_RECV_ENTRY_SPLIT = prove
 (`!l es t i.
     ~(LENGTH l < 2) /\
     SUB_LIST(2,LENGTH l - 2) l =
     APPEND (tls_list tls_key_share_entry es) t /\
     i < LENGTH es
     ==> l = APPEND (SUB_LIST(0,2) l)
              (APPEND (tls_list tls_key_share_entry (SUB_LIST(0,i) es))
               (APPEND (tls_u16(FST(EL i es)))
                (APPEND (tls_uint 2 (LENGTH(SND(EL i es))))
                 (APPEND (SND(EL i es))
                  (APPEND (tls_list tls_key_share_entry
                            (SUB_LIST(i + 1,LENGTH es - (i + 1)) es)) t)))))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV
   [GSYM(ISPECL [`l:byte list`; `2`] SUB_LIST_TOPSPLIT)] THEN
  AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
   [MATCH_MP S2N_KS_RECV_SPLIT_EL th]) THEN
  REWRITE_TAC[S2N_KS_RECV_TLS_LIST_APPEND; TLS_LIST_CLAUSES] THEN
  SUBST1_TAC(ISPEC `EL i (es:(int16#byte list)list)` (GSYM PAIR)) THEN
  REWRITE_TAC[tls_key_share_entry; tls_vector; GSYM APPEND_ASSOC]);;

let S2N_KS_RECV_ENTRY_BYTES = prove
 (`!l es t i.
     ~(LENGTH l < 2) /\
     SUB_LIST(2,LENGTH l - 2) l =
     APPEND (tls_list tls_key_share_entry es) t /\
     i < LENGTH es
     ==> SUB_LIST(2 + LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i) es)),
                  2) l = tls_u16(FST(EL i es)) /\
         SUB_LIST(2 + LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i) es)) +
                  2,2) l = tls_uint 2 (LENGTH(SND(EL i es))) /\
         SUB_LIST(2 + LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i) es)) +
                  4,LENGTH(SND(EL i es))) l = SND(EL i es) /\
         2 + LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i) es)) + 4 +
         LENGTH(SND(EL i es)) <= LENGTH l /\
         LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i + 1) es)) =
         LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i) es)) + 4 +
         LENGTH(SND(EL i es))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP S2N_KS_RECV_ENTRY_SPLIT th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_KS_RECV_SUB_LIST_SUC) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_KS_RECV_TLS_LIST_APPEND; TLS_LIST_CLAUSES; APPEND_NIL;
              LENGTH_APPEND] THEN
  SUBST1_TAC(ISPEC `EL i (es:(int16#byte list)list)` (GSYM PAIR)) THEN
  REWRITE_TAC[tls_key_share_entry; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN
  ABBREV_TAC `P = SUB_LIST(0,2) (l:byte list)` THEN
  ABBREV_TAC `TA = tls_list tls_key_share_entry
                    (SUB_LIST(0,i) (es:(int16#byte list)list))` THEN
  ABBREV_TAC `g = FST(EL i (es:(int16#byte list)list))` THEN
  ABBREV_TAC `k = SND(EL i (es:(int16#byte list)list))` THEN
  ABBREV_TAC `Z = APPEND (tls_list tls_key_share_entry
                   (SUB_LIST(i + 1,LENGTH es - (i + 1))
                     (es:(int16#byte list)list))) (t:byte list)` THEN
  SUBGOAL_THEN `LENGTH(P:byte list) = 2` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j m. SUB_LIST(2 + LENGTH(TA:byte list) + j,m) l =
          SUB_LIST(j,m) (APPEND (tls_u16 g)
                          (APPEND (tls_uint 2 (LENGTH(k:byte list)))
                            (APPEND k Z)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `l:byte list`
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else failwith "") THEN
    FIRST_X_ASSUM(fun th -> if concl th = `LENGTH(P:byte list) = 2`
      then GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV o LAND_CONV)
             [SYM th] else failwith "") THEN
    REWRITE_TAC[S2N_KS_RECV_SUB_LIST_APPEND_RIGHT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `2`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC S2N_KS_RECV_SUB_LIST_EXACT THEN
    REWRITE_TAC[LENGTH_TLS_U16];
    FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `2`]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`tls_u16 g`; `APPEND (tls_uint 2 (LENGTH(k:byte list)))
                     (APPEND k Z)`; `0`; `2`]
      S2N_KS_RECV_SUB_LIST_APPEND_RIGHT) THEN
    REWRITE_TAC[LENGTH_TLS_U16; ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC S2N_KS_RECV_SUB_LIST_EXACT THEN
    REWRITE_TAC[LENGTH_TLS_UINT];
    FIRST_X_ASSUM(MP_TAC o SPECL [`4`; `LENGTH(k:byte list)`]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`APPEND (tls_u16 g) (tls_uint 2 (LENGTH(k:byte list)))`;
                   `APPEND (k:byte list) Z`; `0`; `LENGTH(k:byte list)`]
      S2N_KS_RECV_SUB_LIST_APPEND_RIGHT) THEN
    REWRITE_TAC[LENGTH_TLS_U16; LENGTH_TLS_UINT; LENGTH_APPEND; ADD_CLAUSES;
                GSYM APPEND_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC S2N_KS_RECV_SUB_LIST_EXACT THEN REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `l:byte list`
      then GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th] else failwith "") THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT] THEN
    ARITH_TAC;
    ARITH_TAC]);;

let S2N_KS_RECV_ENTRY_WF = prove
 (`!es i. ALL s2n_key_share_wf_gcc13_O2 es /\ i < LENGTH es
          ==> LENGTH(SND(EL i es)) < 65536`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(ISPEC `EL i (es:(int16#byte list)list)` (GSYM PAIR)) THEN
  REWRITE_TAC[s2n_key_share_wf_gcc13_O2; tls_bounded] THEN ARITH_TAC);;

let S2N_KS_RECV_ENTRY_MEM = prove
 (`!(bdata:int64) (rc:int32) (wc:int32) l es t i s.
     read (memory :> bytelist(word_add bdata (word(val rc)),val wc - val rc))
          s = l /\
     ~(LENGTH l < 2) /\
     SUB_LIST(2,LENGTH l - 2) l =
     APPEND (tls_list tls_key_share_entry es) t /\
     ALL s2n_key_share_wf_gcc13_O2 es /\ i < LENGTH es
     ==> read (memory :> bytes16(word_add bdata
                (word(val rc + 2 +
                      LENGTH(tls_list tls_key_share_entry
                              (SUB_LIST(0,i) es)))))) s =
         word_bytereverse(FST(EL i es)) /\
         read (memory :> bytes16(word_add bdata
                (word(val rc + 2 +
                      LENGTH(tls_list tls_key_share_entry
                              (SUB_LIST(0,i) es)) + 2)))) s =
         word_bytereverse(word(LENGTH(SND(EL i es)))) /\
         read (memory :> bytelist(word_add bdata
                (word(val rc + 2 +
                      LENGTH(tls_list tls_key_share_entry
                              (SUB_LIST(0,i) es)) + 4)),
                LENGTH(SND(EL i es)))) s = SND(EL i es) /\
         val rc + 2 + LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i) es)) +
         4 + LENGTH(SND(EL i es)) <= val wc /\
         LENGTH(SND(EL i es)) < 65536`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`es:(int16#byte list)list`; `i:num`]
    S2N_KS_RECV_ENTRY_WF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`;
                `i:num`] S2N_KS_RECV_ENTRY_BYTES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `off = LENGTH(tls_list tls_key_share_entry
                            (SUB_LIST(0,i) (es:(int16#byte list)list)))` THEN
  ABBREV_TAC `g = FST(EL i (es:(int16#byte list)list))` THEN
  ABBREV_TAC `k = SND(EL i (es:(int16#byte list)list))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_KS_RECV_BYTELIST_LENGTH) THEN
  SUBGOAL_THEN
   `!j. word_add bdata (word(val(rc:int32) + j)):int64 =
        word_add (word_add bdata (word(val rc))) (word j)`
   (fun th -> REWRITE_TAC[th; GSYM ADD_ASSOC]) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                  `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                  `2 + off`; `s:armstate`] S2N_KS_RECV_BYTES16) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[WORD_BYTEREVERSE_BYTEREVERSE]
      `word_bytereverse (x:int16) = y ==> x = word_bytereverse y`) THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[tls_u16; TLS_NUM_TLS_UINT] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `g:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                  `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                  `2 + off + 2`; `s:armstate`] S2N_KS_RECV_BYTES16) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[WORD_BYTEREVERSE_BYTEREVERSE]
      `word_bytereverse (x:int16) = y ==> x = word_bytereverse y`) THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[TLS_NUM_TLS_UINT; VAL_WORD; DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                  `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                  `2 + off + 4`; `LENGTH(k:byte list)`; `s:armstate`]
      S2N_KS_RECV_BYTELIST_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_ARITH_TAC]);;

let S2N_KS_RECV_REST_MEM = prove
 (`!(bdata:int64) (rc:int32) (wc:int32) l es t s.
     read (memory :> bytelist(word_add bdata (word(val rc)),val wc - val rc))
          s = l /\
     ~(LENGTH l < 2) /\ val rc <= val wc /\
     SUB_LIST(2,LENGTH l - 2) l =
     APPEND (tls_list tls_key_share_entry es) t
     ==> val rc + 2 + LENGTH(tls_list tls_key_share_entry es) + LENGTH t =
         val wc /\
         (2 <= LENGTH t
          ==> read (memory :> bytes16(word_add bdata
                (word(val rc + 2 + LENGTH(tls_list tls_key_share_entry es)))))
               s = word_bytereverse(word(tls_num(SUB_LIST(0,2) t)))) /\
         (4 <= LENGTH t
          ==> read (memory :> bytes16(word_add bdata
                (word(val rc + 2 + LENGTH(tls_list tls_key_share_entry es) +
                      2)))) s =
              word_bytereverse(word(tls_num(SUB_LIST(2,2) t))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_KS_RECV_BYTELIST_LENGTH) THEN
  ABBREV_TAC `off = LENGTH(tls_list tls_key_share_entry
                            (es:(int16#byte list)list))` THEN
  SUBGOAL_THEN
   `l = APPEND (SUB_LIST(0,2) l)
         (APPEND (tls_list tls_key_share_entry es) (t:byte list))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV
     [GSYM(ISPECL [`l:byte list`; `2`] SUB_LIST_TOPSPLIT)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,2) (l:byte list)) = 2` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j m. SUB_LIST(2 + off + j,m) l = SUB_LIST(j,m) (t:byte list)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `l:byte list`
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else failwith "") THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `LENGTH(SUB_LIST(0,2) (l:byte list)) = 2`
      then GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV o LAND_CONV)
             [SYM th] else failwith "") THEN
    EXPAND_TAC "off" THEN
    REWRITE_TAC[S2N_KS_RECV_SUB_LIST_APPEND_RIGHT];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(l:byte list) = 2 + off + LENGTH(t:byte list)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `l:byte list`
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else failwith "") THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. word_add bdata (word(val(rc:int32) + j)):int64 =
        word_add (word_add bdata (word(val rc))) (word j)`
   (fun th -> REWRITE_TAC[th; GSYM ADD_ASSOC]) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                  `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                  `2 + off`; `s:armstate`] S2N_KS_RECV_BYTES16) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `2`] o check (is_forall o concl)) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[WORD_BYTEREVERSE_BYTEREVERSE]
      `word_bytereverse (x:int16) = y ==> x = word_bytereverse y`) THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `SUB_LIST(0,2) (t:byte list)` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= l ==> MIN 2 (l - 0) = 2`] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC THEN
    MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                  `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                  `2 + off + 2`; `s:armstate`] S2N_KS_RECV_BYTES16) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `2`] o check (is_forall o concl)) THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[WORD_BYTEREVERSE_BYTEREVERSE]
      `word_bytereverse (x:int16) = y ==> x = word_bytereverse y`) THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `SUB_LIST(2,2) (t:byte list)` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN
    ASM_SIMP_TAC[ARITH_RULE `4 <= l ==> MIN 2 (l - 2) = 2`] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The machine code, the calls of the callees (S2N_SUBROUTINE_SIM_TAC) and   *)
(* the callee-saved registers.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_key_share_recv"; "plt_tls_get_addr"];;

let s2n_ks_recv_ex = S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_EXEC;;

let s2n_ks_recv_cstrace = S2N_CALCULATE_STACKTRACE_TAC s2n_ks_recv_ex;;

let s2n_ks_recv_csub =
  (layout "s2n_calculate_stacktrace",
   (fun k -> s2n_ks_recv_cstrace [`pc:num`; `read X30 s`] k));;

let s2n_ks_recv_sim th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_ks_recv_ex, th);;

let S2N_KS_RECV_SP_NONZERO = prove
 (`!sp:int64 k. 2464 <= val(word_add sp (word 2464)) /\ 0 < k /\ k <= 2464
                ==> ~(word_add sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                                  DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ 2464 MOD 2 EXP 64 = 2464`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + 2464 < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + k) MOD 2 EXP 64 = val sp + k`
     SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `2464 <= (val(sp:int64) + 2464) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + 2464) MOD 2 EXP 64 = (val sp + 2464) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_KS_RECV_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_KS_RECV_PRESERVED_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
  ENSURES_PRESERVED_TAC "x27_init" `X27` THEN
  ENSURES_PRESERVED_TAC "x28_init" `X28`;;

(* ------------------------------------------------------------------------- *)
(* The length of the vector (the first s2n_stuffer_read_uint16), the head of *)
(* the main loop, and the checks of a HelloRetryRequest after the last entry *)
(* (the path of an empty vector).                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_recv_ru16_0 = s2n_ks_recv_sim
  S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`extension:int64`; `word_add stackpointer (word 2282):int64`;
   `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
   `read (memory :> bytes16(word_add bdata (word(val(rc:int32))))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_KS_RECV_LEN16 = prove
 (`!(bdata:int64) (rc:int32) (wc:int32) l s.
     read (memory :> bytelist(word_add bdata (word(val rc)),val wc - val rc))
          s = l /\
     2 <= LENGTH l
     ==> read (memory :> bytes16(word_add bdata (word(val rc)))) s =
         word_bytereverse(word(tls_num(SUB_LIST(0,2) l)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_KS_RECV_BYTELIST_LENGTH) THEN
  MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                `val(wc:int32) - val(rc:int32)`; `l:byte list`; `0`;
                `s:armstate`] S2N_KS_RECV_BYTES16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL; WORD_BYTEREVERSE_BYTEREVERSE]);;

let S2N_KS_RECV_ZX16 = prove
 (`!n. n < 65536
       ==> word_zx(word_zx(word n:int16):int64):int32 = word n /\
           word_zx(word n:int16):int32 = word n /\
           word_zx(word n:int16):int64 = word n /\
           val(word n:int32) = n /\ val(word n:int16) = n /\
           val(word n:int64) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 16 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_KS_RECV_VAL_SUB = prove
 (`!x y:int32. val y <= val x ==> val(word_sub x y) = val x - val y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KS_RECV_VAL_ADD = prove
 (`!x:int32 k. val x + k < 2 EXP 32 ==> val(word_add x (word k)) = val x + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let S2N_KS_RECV_LENGTH_TEST = prove
 (`!(rc:int32) (wc:int32) n.
     val rc + 2 <= val wc /\ n < 65536
     ==> (val(word_sub (word_sub wc (word_add rc (word 2))) (word n)) = 0 <=>
          val wc - val rc - 2 = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add (rc:int32) (word 2)) = val rc + 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KS_RECV_VAL_ADD THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (rc:int32) (word 2)) <= val(wc:int32)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_KS_RECV_VAL_SUB; S2N_KS_RECV_ZX16] THEN ARITH_TAC);;

let S2N_KS_RECV_LENGTH_BOUND = prove
 (`!l:byte list. ~(LENGTH l < 2) ==> tls_num(SUB_LIST(0,2) l) < 65536`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 2) ==> MIN 2 (l - 0) = 2`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let s2n_ks_recv_ru16_1 = s2n_ks_recv_sim
  S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`extension:int64`; `word_add stackpointer (word 2282):int64`;
   `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
   `word_bytereverse(word n:int16)`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_KS_RECV_LEN16_TAC =
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `l:byte list`
    then MP_TAC(MATCH_MP S2N_KS_RECV_LEN16 (CONJ th
            (MP (ARITH_RULE `~(LENGTH(l:byte list) < 2) ==> 2 <= LENGTH l`)
                (ASSUME `~(LENGTH(l:byte list) < 2)`))))
    else failwith "") THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_KS_RECV_HEAD_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_KS_RECV_LEN16_TAC THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (1--12) THEN s2n_ks_recv_ru16_1 13 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (14--18) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64;
    MP (SPEC `n:num` S2N_KS_RECV_ZX16) (ASSUME `n < 65536`)]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [19];;

let S2N_KS_RECV_UNWIND2 = prove
 (`!P (a:A) (b:B). (!x y. a = x /\ b = y ==> P x y) <=> P a b`,
  MESON_TAC[]);;

let s2n_ks_recv_ishrr_tac = s2n_ks_recv_sim
  S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
   `htype:int32`; `pc:num`; `read X30 s`; `read SP s`];;

let s2n_ks_recv_sethrr_tac = s2n_ks_recv_sim
  S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
   `htype:int32`; `sm:int32`; `eds:int32`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_ks_recv_hrr_subs =
  [s2n_ks_recv_csub;
   layout "s2n_is_hello_retry_handshake", s2n_ks_recv_ishrr_tac;
   layout "s2n_set_hello_retry_required", s2n_ks_recv_sethrr_tac];;

let S2N_KS_RECV_HRR_SPLIT_TAC ck cc (path:tactic) =
  let valtac x =
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0] o
      check (fun th -> concl th = mk_neg(mk_eq(x,`word 0:int64`)))) in
  ASM_CASES_TAC
   `33 < val (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv) /\
    bit 4 (htype:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [path;
    ASM_CASES_TAC (mk_eq(ck,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
     [ASM_CASES_TAC (mk_eq(cc,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
       [ASM_CASES_TAC `val(actual:byte) <= 33` THEN ASM_REWRITE_TAC[] THENL
         [path;
          ASM_CASES_TAC `sm:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
           [path; path]];
        valtac cc THEN path];
      valtac ck THEN path]];;

let S2N_KS_RECV_WC_EQ_TAC =
  SUBGOAL_THEN `word_add rc (word 2):int32 = wc` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`rc:int32`; `2`] S2N_KS_RECV_VAL_ADD) THEN
    UNDISCH_TAC `SUB_LIST(2,LENGTH l - 2) (l:byte list) = []` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_SUB_LIST] THEN
    MAP_EVERY UNDISCH_TAC [`~(LENGTH(l:byte list) < 2)`;
      `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) + 2 <= val(wc:int32)`; `val(wc:int32) < 2 EXP 32`] THEN
    ARITH_TAC;
    ALL_TAC];;

let s2n_ks_recv_pathA =
  S2N_KS_RECV_HEAD_TAC THEN S2N_PC_TAC[] THEN S2N_KS_RECV_WC_EQ_TAC THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (20--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (28--32) THEN
  S2N_RUN_TAC (s2n_ks_recv_ex, s2n_ks_recv_hrr_subs) THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* Reading the entry at the cursor cur: its code and the length of its share *)
(* (s2n_stuffer_read_uint16), the share (s2n_stuffer_raw_read,               *)
(* s2n_blob_init, s2n_stuffer_init, s2n_stuffer_skip_write) and the ECC      *)
(* preferences, with the facts of a path up to them (S2N_KS_RECV_S1_TAC).    *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_VAL_ADD_LE = prove
 (`!(rc:int32) (wc:int32) k.
     val rc + k <= val wc ==> val(word_add rc (word k)) = val rc + k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KS_RECV_VAL_ADD THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  UNDISCH_TAC `val(rc:int32) + k <= val(wc:int32)` THEN ARITH_TAC);;

let s2n_ks_recv_rd_args u rct wt =
  [`extension:int64`; u; `bdata:int64`; `bsize:int32`; rct; `wc:int32`; wt;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_ks_recv_rd u rct wt =
  s2n_ks_recv_sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (s2n_ks_recv_rd_args u rct wt);;

let s2n_ks_recv_rd_any u rct =
  s2n_ks_recv_rd u rct (subst [rct,`rr:int32`]
    `read (memory :> bytes16(word_add bdata (word(val(rr:int32))))) s`);;

let s2n_ks_recv_u1 = `word_add stackpointer (word 2284):int64`
and s2n_ks_recv_u2 = `word_add stackpointer (word 2286):int64`;;

let S2N_KS_RECV_TO_HEAD_TAC =
  S2N_KS_RECV_HEAD_TAC THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (20--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [28] THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (29--37);;

let S2N_KS_RECV_SP_FACTS_TAC offs =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral k]
      S2N_KS_RECV_SP_NONZERO) THEN
    ANTS_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC])
  offs;;

let S2N_KS_RECV_HEAD0_TAC pre =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_KS_RECV_LEN16_TAC THEN
  pre THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (1--12) THEN s2n_ks_recv_ru16_1 13 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (14--18) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64;
    MP (SPEC `n:num` S2N_KS_RECV_ZX16) (ASSUME `n < 65536`)]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [19] THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (20--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [28] THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (29--37);;

let S2N_KS_RECV_REST_FACTS_TAC es sname bounds =
  let s = mk_var(sname,`:armstate`) in
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `l:byte list` &&
                           free_in s (concl th)
    then MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`;
                       `l:byte list`; es; `t:byte list`; s]
                      S2N_KS_RECV_REST_MEM)
    else failwith "") THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TLS_LIST_CLAUSES; APPEND] THEN
    UNDISCH_TAC `val(rc:int32) + 2 <= val(wc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; ADD_CLAUSES] THEN
  DISCH_THEN(fun th ->
    let _,rest = CONJ_PAIR th in
    let i2,i4 = CONJ_PAIR rest in
    MAP_EVERY (fun b ->
      let ith = if b = 2 then i2 else i4 in
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (MP ith (ASSUME(lhand(concl ith)))))) bounds);;

let S2N_KS_RECV_ENTRY_MEM_AT = prove
 (`!(bdata:int64) (rc:int32) (wc:int32) l es t i s r.
     read (memory :> bytelist(word_add bdata (word(val rc)),val wc - val rc))
          s = l /\
     ~(LENGTH l < 2) /\
     SUB_LIST(2,LENGTH l - 2) l =
     APPEND (tls_list tls_key_share_entry es) t /\
     ALL s2n_key_share_wf_gcc13_O2 es /\ i < LENGTH es /\
     val rc + 2 + LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i) es)) = r
     ==> read (memory :> bytes16(word_add bdata (word r))) s =
         word_bytereverse(FST(EL i es)) /\
         read (memory :> bytes16(word_add bdata (word(r + 2)))) s =
         word_bytereverse(word(LENGTH(SND(EL i es)))) /\
         read (memory :> bytelist(word_add bdata (word(r + 4)),
                                  LENGTH(SND(EL i es)))) s = SND(EL i es) /\
         r + 4 + LENGTH(SND(EL i es)) <= val wc /\
         LENGTH(SND(EL i es)) < 65536`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `r:num`)) THEN
  MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`; `l:byte list`;
                `es:(int16#byte list)list`; `t:byte list`; `i:num`;
                `s:armstate`] S2N_KS_RECV_ENTRY_MEM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD_ASSOC]);;

let S2N_KS_RECV_BYTES24_FIELDS = prove
 (`!(a:int64) s V.
     read (memory :> bytes(a,24)) s = V
     ==> read (memory :> bytes64 a) s = word(V MOD 2 EXP 64) /\
         read (memory :> bytes32(word_add a (word 8))) s =
         word((V DIV 2 EXP 64) MOD 2 EXP 32)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  CONJ_TAC THEN AP_TERM_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
    REWRITE_TAC[READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
                ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
    REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_KS_RECV_NOCARRY_N = prove
 (`!n. n < 2 EXP 32
       ==> !x:int32. (&(val x) - &n:int = &(val(word_sub x (word n)))) <=>
                     n <= val x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int32`; `word n:int32`] NOCARRY_WORD_SUB) THEN
  SUBGOAL_THEN `val(word n:int32) = n` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_KS_RECV_ADD_NONZERO = prove
 (`!(p:int64) k n. ~(p = word 0) /\ val p + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add p (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                                  DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(val(p:int64) + k MOD 2 EXP 64) MOD 2 EXP 64 = val p + k`
   SUBST1_TAC THENL
   [SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT; MATCH_MP_TAC MOD_LT] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_KS_RECV_WREG_TAC sname reg v =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                       [reg; s]), v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
    ALL_TAC];;

let s2n_ks_recv_rraw_tac cur len = s2n_ks_recv_sim
  S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`extension:int64`; mk_comb(`word:num->int32`,len); `bdata:int64`;
   mk_binop `word_add:int32->int32->int32` cur `word 4:int32`; `wc:int32`;
   `read (memory :> bytes8(word_add extension (word 36))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let s2n_ks_recv_binit_tac cur len = s2n_ks_recv_sim
  S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`word_add stackpointer (word 2296):int64`;
   subst [cur,`cur:int32`] `word_add bdata (word(val(cur:int32) + 4)):int64`;
   mk_comb(`word:num->int32`,len);
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let s2n_ks_recv_sinit_tac = s2n_ks_recv_sim
  S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`word_add stackpointer (word 2320):int64`;
   `word_add stackpointer (word 2296):int64`; `V24:num`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let s2n_ks_recv_sskip_tac len k =
  ASSUME_TAC(SPEC len LE_0) THEN
  ASSUME_TAC(SPEC len (ARITH_RULE `!n. ~(n < 0 + n)`)) THEN
  s2n_ks_recv_sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`word_add stackpointer (word 2320):int64`; mk_comb(`word:num->int32`,len);
   mk_comb(`word:num->int32`,len); `word 0:int32`; `word 0:int32`;
   `read (memory :> bytes8(word_add stackpointer (word 2356))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`] k;;

let s2n_ks_recv_eccp_tac = s2n_ks_recv_sim
  S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `word_add stackpointer (word 2288):int64`; `config:int64`;
   `override:int64`; `cpolicy:int64`; `ep:int64`; `pc:num`; `read X30 s`;
   `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

(* The 24 bytes of the blob of the share as the value V24, with its two     *)
(* fields as pure facts                                                     *)
let S2N_KS_RECV_V24_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  ABBREV_TAC (mk_eq(`V24:num`,
    list_mk_comb(`read:(armstate,num)component->armstate->num`,
      [`memory :> bytes(word_add stackpointer (word 2296),24)`; s]))) THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     rhs(concl th) = `V24:num`) asl) in
    let fth = CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                        DEPTH_CONV NUM_ADD_CONV)
               (MATCH_MP S2N_KS_RECV_BYTES24_FIELDS th) in
    let l1 = lhs(concl(CONJUNCT1 fth)) and l2 = lhs(concl(CONJUNCT2 fth)) in
    let k1 = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l1)
                      asl)
    and k2 = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l2)
                      asl) in
    ASSUME_TAC(TRANS (SYM(CONJUNCT1 fth)) k1) THEN
    ASSUME_TAC(TRANS (SYM(CONJUNCT2 fth)) k2));;

let S2N_KS_RECV_V24_AFTER_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let lt = mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
      `memory :> bytes(word_add stackpointer (word 2320),24)`), s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
      rand(concl th) = `V24:num` && lhand(concl th) = lt) asl) in
    let fth = CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                        DEPTH_CONV NUM_ADD_CONV)
               (MATCH_MP S2N_KS_RECV_BYTES24_FIELDS th) in
    let p1 = snd(find (fun (_,th) -> is_eq(concl th) &&
               lhs(concl th) = rand(concl(CONJUNCT1 fth))) asl)
    and p2 = snd(find (fun (_,th) -> is_eq(concl th) &&
               lhs(concl th) = rand(concl(CONJUNCT2 fth))) asl) in
    ASSUME_TAC(TRANS (CONJUNCT1 fth) p1) THEN
    ASSUME_TAC(TRANS (CONJUNCT2 fth) p2));;

let S2N_KS_RECV_PC2_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC ths THEN ASM_REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_KS_RECV_S1_TAC b cur g kk =
  let len = mk_comb(`LENGTH:byte list->num`,kk) in
  let wl16 = mk_comb(`word:num->int16`,len)
  and wl32 = mk_comb(`word:num->int32`,len) in
  let cur2 = mk_binop `word_add:int32->int32->int32` cur `word 2:int32` in
  let st k = "s"^string_of_int k in
  let zx16all = MP (SPEC len S2N_KS_RECV_ZX16)
               (ASSUME(mk_binop `(<):num->num->bool` len `65536`)) in
  let zx16 = let c = CONJUNCTS zx16all in
             end_itlist CONJ [el 0 c; el 1 c; el 2 c] in
  let nocarry = MP (SPEC len S2N_KS_RECV_NOCARRY_N)
    (MP (ARITH_RULE(mk_imp(mk_binop `(<):num->num->bool` len `65536`,
                           mk_binop `(<):num->num->bool` len `2 EXP 32`)))
        (ASSUME(mk_binop `(<):num->num->bool` len `65536`))) in
  ARM_STEPS_TAC s2n_ks_recv_ex ((b+1)--(b+3)) THEN
  s2n_ks_recv_rd s2n_ks_recv_u1 cur
    (mk_comb(`word_bytereverse:int16->int16`,g)) (b+4) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex ((b+5)--(b+8)) THEN
  s2n_ks_recv_rd s2n_ks_recv_u2 cur2
    (mk_comb(`word_bytereverse:int16->int16`,wl16)) (b+9) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex ((b+10)--(b+14)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; zx16]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [b+15] THEN
  S2N_KS_RECV_PC2_TAC[nocarry; NOCARRY_WORD_SUB; zx16] THEN
  ARM_STEPS_TAC s2n_ks_recv_ex ((b+16)--(b+17)) THEN
  S2N_KS_RECV_WREG_TAC (st(b+17)) `W1` wl32 THEN
  s2n_ks_recv_rraw_tac cur len (b+18) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex ((b+19)--(b+23)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; zx16]) THEN
  S2N_KS_RECV_WREG_TAC (st(b+23)) `W2` wl32 THEN
  s2n_ks_recv_binit_tac cur len (b+24) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex ((b+25)--(b+29)) THEN
  S2N_KS_RECV_V24_TAC (st(b+29)) THEN
  s2n_ks_recv_sinit_tac (b+30) THEN
  S2N_KS_RECV_V24_AFTER_TAC THEN
  ARM_STEPS_TAC s2n_ks_recv_ex ((b+31)--(b+34)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; zx16]) THEN
  S2N_KS_RECV_WREG_TAC (st(b+34)) `W1` wl32 THEN
  s2n_ks_recv_sskip_tac len (b+35) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex ((b+36)--(b+44)) THEN
  s2n_ks_recv_eccp_tac (b+45);;

let S2N_KS_RECV_ENTRY_FACTS_TAC sname i cur =
  let s = mk_var(sname,`:armstate`) in
  let kk = subst [i,`i:num`] `SND(EL i (es:(int16#byte list)list))` in
  let len = mk_comb(`LENGTH:byte list->num`,kk) in
  let fits = subst [cur,`cur:int32`; len,`len:num`]
               `val(cur:int32) + 4 + len <= val(wc:int32)` in
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `l:byte list` &&
                           free_in s (concl th)
    then MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`; `l:byte list`;
                       `es:(int16#byte list)list`; `t:byte list`; i; s;
                       mk_comb(`val:int32->num`,cur)] S2N_KS_RECV_ENTRY_MEM_AT)
    else failwith "") THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES; TLS_LIST_CLAUSES; LENGTH; ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN (subst [cur,`cur:int32`; len,`len:num`]
   `val(word_add (cur:int32) (word 2)) = val (cur:int32) + 2 /\
    val(word_add (cur:int32) (word 4)) = val (cur:int32) + 4`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_KS_RECV_VAL_ADD THEN
    MAP_EVERY UNDISCH_TAC [fits; `val(wc:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [cur,`cur:int32`; len,`len:num`]
   `len <= val(word_sub wc (word_add (cur:int32) (word 4)))`)
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`wc:int32`;
                  mk_binop `word_add:int32->int32->int32` cur `word 4:int32`]
      S2N_KS_RECV_VAL_SUB) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
       lhs(concl th) =
         mk_comb(`val:int32->num`,
                 mk_binop `word_add:int32->int32->int32` cur `word 4:int32`)
       then REWRITE_TAC[th] else failwith "") THEN
    ANTS_TAC THENL
     [UNDISCH_TAC fits THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC fits THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [cur,`cur:int32`; len,`len:num`]
   `~(val(wc:int32) < val (cur:int32) + 2) /\
    ~(val wc < (val (cur:int32) + 2) + 2) /\
    val (cur:int32) <= val wc /\ val (cur:int32) + 2 <= val wc /\
    val (cur:int32) + 4 <= val wc /\
    ~(val wc < (val (cur:int32) + 4) + len)`) STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC fits THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (subst [len,`len:num`]
   `val(word 0:int32) = 0 /\ val(word 0:int32) <= len /\
    ~(len < val(word 0:int32) + len) /\
    val(word len:int32) = len /\ val(word len:int16) = len`)
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0; VAL_WORD; DIMINDEX_32; DIMINDEX_16] THEN
    REPEAT CONJ_TAC THEN TRY ARITH_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC (subst [len,`len:num`] `len < 65536`) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [cur,`cur:int32`; len,`len:num`]
   `~(~(word len:int32 = word 0) /\
      word_add bdata (word(val(cur:int32) + 4)):int64 = word 0)`)
  ASSUME_TAC THENL
   [ASM_CASES_TAC (subst [len,`len:num`] `len = 0`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~b ==> ~(a /\ b)`) THEN
    MATCH_MP_TAC S2N_KS_RECV_ADD_NONZERO THEN
    EXISTS_TAC `val(bsize:int32)` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [fits; `val(wc:int32) <= val(bsize:int32)`;
      subst [len,`len:num`] `~(len = 0)`] THEN
    ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The first entry when the ECC preferences cannot be read (C1).             *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_MP_COND_TAC hyp =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = hyp
    then STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (MP th (ASSUME hyp)))
    else failwith "S2N_KS_RECV_MP_COND_TAC");;

let S2N_KS_RECV_C1_PATH_TAC =
  S2N_KS_RECV_SP_FACTS_TAC [2284; 2286; 2288; 2296; 2320; 2360; 2368] THEN
  S2N_KS_RECV_PRESERVED_TAC THEN
  S2N_KS_RECV_HEAD0_TAC ALL_TAC THEN
  ABBREV_TAC `cur = word_add rc (word 2):int32` THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = `val(cur:int32) = val(rc:int32) + 2`)) THEN
  S2N_KS_RECV_ENTRY_FACTS_TAC "s37" `0` `cur:int32` THEN
  S2N_KS_RECV_S1_TAC 37 `cur:int32` `FST(EL 0 (es:(int16#byte list)list))`
    `SND(EL 0 (es:(int16#byte list)list))` THEN
  S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* Subregions of separated regions, and the predicate of the tables of the   *)
(* preferences (pointers, codes, curves, KEMs and their fields).             *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_NONOVERLAPPING_SUB = prove
 (`!(a:int64) n k m (b:int64) l.
     nonoverlapping (a,n) (b,l) /\ k + m <= n
     ==> nonoverlapping (word_add a (word k),m) (b,l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[nonoverlapping] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`val(a:int64)`; `n:num`; `val(b:int64)`; `l:num`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM nonoverlapping];
    REWRITE_TAC[CONTAINED_MODULO_WORDWISE] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM; GSYM WORD_ADD_ASSOC;
                GSYM WORD_ADD] THEN
    X_GEN_TAC `x:int64` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k + i:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i < m` THEN UNDISCH_TAC `k + m <= n` THEN ARITH_TAC;
    REWRITE_TAC[CONTAINED_MODULO_REFL; LE_REFL]]);;

let S2N_KS_RECV_NONOVERLAPPING_SUB0 = prove
 (`!(a:int64) n m (b:int64) l.
     nonoverlapping (a,n) (b,l) /\ m <= n ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`; `m:num`; `b:int64`; `l:num`]
    S2N_KS_RECV_NONOVERLAPPING_SUB) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0]);;

let S2N_KS_RECV_NONOVERLAPPING_SUB2 = prove
 (`!(a:int64) k0 n (b:int64) l.
     nonoverlapping (word_add a (word k0),n) (b,l)
     ==> !k m. k0 <= k /\ k + m <= k0 + n
               ==> nonoverlapping (word_add a (word k),m) (b,l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (a:int64) (word k) =
                word_add (word_add a (word k0)) (word(k - k0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `k0 <= k` THEN ARITH_TAC;
    MATCH_MP_TAC S2N_KS_RECV_NONOVERLAPPING_SUB THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`k0 <= k`; `k + m <= k0 + n`] THEN ARITH_TAC]);;

let S2N_KS_RECV_SUBREGION_TAC =
  let num_tac = CONV_TAC NUM_REDUCE_CONV THEN NO_TAC in
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_KS_RECV_NONOVERLAPPING_SUB2 th) THEN num_tac)
  ORELSE
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ]
      S2N_KS_RECV_NONOVERLAPPING_SUB) th) THEN num_tac) ORELSE
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ]
      S2N_KS_RECV_NONOVERLAPPING_SUB0) th) THEN num_tac);;

let s2n_ks_recv_tables = new_definition
 `s2n_ks_recv_tables nc (carr:int64) (cp:num->int64) (cid:num->int16)
     (csz:num->byte) nk (garr:int64) (kg:num->int64) (kid:num->int16)
     (kcv:num->int64) (kkm:num->int64) (knid:num->int32) (kfirst:num->byte)
     (kcs:num->byte) (kpk:num->int16) (s:armstate) <=>
    (!j. j < nc
         ==> read (memory :> bytes64(word_add carr (word(8 * j)))) s = cp j /\
             read (memory :> bytes16(cp j)) s = cid j /\
             read (memory :> bytes8(word_add (cp j) (word 16))) s = csz j) /\
    (!j. j < nk
         ==> read (memory :> bytes64(word_add garr (word(8 * j)))) s = kg j /\
             read (memory :> bytes16(word_add (kg j) (word 8))) s = kid j /\
             read (memory :> bytes64(word_add (kg j) (word 16))) s = kcv j /\
             read (memory :> bytes64(word_add (kg j) (word 24))) s = kkm j /\
             read (memory :> bytes8(word_add (kg j) (word 32))) s = kfirst j /\
             (~(kcv j = word 0) /\ ~(kkm j = word 0)
              ==> read (memory :> bytes32(word_add (kkm j) (word 8))) s =
                  knid j /\
                  read (memory :> bytes16(word_add (kkm j) (word 14))) s =
                  kpk j /\
                  read (memory :> bytes8(word_add (kcv j) (word 16))) s =
                  kcs j))`;;

let S2N_KS_RECV_READ_KEEP = prove
 (`!(a:int64) s s'.
     (read (memory :> bytes(a,1)) s' = read (memory :> bytes(a,1)) s
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     (read (memory :> bytes(a,2)) s' = read (memory :> bytes(a,2)) s
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s) /\
     (read (memory :> bytes(a,4)) s' = read (memory :> bytes(a,4)) s
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s) /\
     (read (memory :> bytes(a,8)) s' = read (memory :> bytes(a,8)) s
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s)`,
  REWRITE_TAC[bytes8; bytes16; bytes32; bytes64; READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[]);;

let S2N_KS_RECV_TABLES_KEEP = prove
 (`!nc carr cp cid csz nk garr kg kid kcv kkm knid kfirst kcs kpk
    (b1:int64) m1 (b2:int64) m2 (b3:int64) m3 (b4:int64) m4 (b5:int64) m5
    s s'.
     (!a n. nonoverlapping (a,n) (b1,m1) /\ nonoverlapping (a,n) (b2,m2) /\
            nonoverlapping (a,n) (b3,m3) /\ nonoverlapping (a,n) (b4,m4) /\
            nonoverlapping (a,n) (b5,m5)
            ==> read (memory :> bytes(a,n)) s' =
                read (memory :> bytes(a,n)) s) /\
     (!j. j < nc
          ==> ALL (nonoverlapping (word_add carr (word(8 * j)),8))
                  [b1,m1; b2,m2; b3,m3; b4,m4; b5,m5] /\
              ALL (nonoverlapping (cp j,17))
                  [b1,m1; b2,m2; b3,m3; b4,m4; b5,m5]) /\
     (!j. j < nk
          ==> ALL (nonoverlapping (word_add garr (word(8 * j)),8))
                  [b1,m1; b2,m2; b3,m3; b4,m4; b5,m5] /\
              ALL (nonoverlapping (kg j,40))
                  [b1,m1; b2,m2; b3,m3; b4,m4; b5,m5] /\
              (~(kcv j = word 0) /\ ~(kkm j = word 0)
               ==> ALL (nonoverlapping (word_add (kkm j) (word 8),8))
                       [b1,m1; b2,m2; b3,m3; b4,m4; b5,m5] /\
                   ALL (nonoverlapping (word_add (kcv j) (word 16),1))
                       [b1,m1; b2,m2; b3,m3; b4,m4; b5,m5])) /\
     s2n_ks_recv_tables nc carr cp cid csz nk garr kg kid kcv kkm knid
       kfirst kcs kpk s
     ==> s2n_ks_recv_tables nc carr cp cid csz nk garr kg kid kcv kkm knid
           kfirst kcs kpk s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ks_recv_tables; ALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "keep")
   (CONJUNCTS_THEN2 (LABEL_TAC "nj")
     (CONJUNCTS_THEN2 (LABEL_TAC "nk") (CONJUNCTS_THEN2
       (LABEL_TAC "tj") (LABEL_TAC "tk"))))) THEN
  let keep_tac =
    MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL S2N_KS_RECV_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 1 (CONJUNCTS(SPEC_ALL S2N_KS_RECV_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL S2N_KS_RECV_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL S2N_KS_RECV_READ_KEEP))) in
  let rd_tac =
    W(fun (asl,w) ->
      let l = lhs w in
      SUBGOAL_THEN (mk_eq(l,vsubst [`s:armstate`,`s':armstate`] l))
       SUBST1_TAC THENL
       [keep_tac THEN USE_THEN "keep" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE S2N_KS_RECV_SUBREGION_TAC ORELSE
         NONOVERLAPPING_TAC);
        ALL_TAC]) in
  let inst lab x hyp =
    USE_THEN lab (fun th -> STRIP_ASSUME_TAC(MP (SPEC x th) (ASSUME hyp))) in
  let mp_last hyp =
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = hyp
      then STRIP_ASSUME_TAC(MP th (ASSUME hyp)) else failwith "") in
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    inst "nj" `j:num` `j < nc` THEN inst "tj" `j:num` `j < nc` THEN
    REPEAT CONJ_TAC THEN rd_tac THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    inst "nk" `j:num` `j < nk` THEN inst "tk" `j:num` `j < nk` THEN
    REPEAT CONJ_TAC THEN TRY(rd_tac THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    DISCH_TAC THEN
    mp_last `~((kcv:num->int64) j = word 0) /\ ~((kkm:num->int64) j = word 0)`
    THEN mp_last
     `~((kcv:num->int64) j = word 0) /\ ~((kkm:num->int64) j = word 0)` THEN
    REPEAT CONJ_TAC THEN rd_tac THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Keeping the tables through the frame (after                              *)
(* s2n_client_supported_groups_recv_proof.ml).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_SEQ_KEEPS = prove
 (`!(r1:armstate->armstate->bool) r2 (c:(armstate,V)component).
     (!s s'. r1 s s' ==> read c s' = read c s) /\
     (!s s'. r2 s s' ==> read c s' = read c s)
     ==> !s s'. (r1 ,, r2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_KS_RECV_MAYCHANGE_KEEP_TAC : tactic =
  fun (asl,w) ->
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th ->
      match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allg = lhand(lhand(concl pth)) in
    let allth = TAC_PROOF((asl,allg),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w);;

let rec S2N_KS_RECV_KEEPS_TAC g =
  ((MATCH_MP_TAC S2N_KS_RECV_SEQ_KEEPS THEN CONJ_TAC THEN
    S2N_KS_RECV_KEEPS_TAC) ORELSE
   (REPEAT GEN_TAC THEN DISCH_TAC THEN S2N_KS_RECV_MAYCHANGE_KEEP_TAC)) g;;

let S2N_KS_RECV_FRAME_TAC =
  W(fun (asl,w) ->
    let c = rand w in
    let tm = list_mk_forall([`s:armstate`; `s':armstate`],
      mk_imp(list_mk_comb(c,[`s:armstate`; `s':armstate`]),
       `!a n. nonoverlapping (a,n) (conn:int64,4280) /\
              nonoverlapping (a,n) (stackpointer:int64,2464) /\
              nonoverlapping (a,n) (tlsb:int64,36) /\
              nonoverlapping (a,n) (extension:int64,40) /\
              nonoverlapping (a,n) (lr:int64,ll)
              ==> read (memory :> bytes(a,n)) s' =
                  read (memory :> bytes(a,n)) s`)) in
    SUBGOAL_THEN tm (LABEL_TAC "frame") THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC (list_mk_comb(c,[`s:armstate`; `s':armstate`])) THEN
      SPEC_TAC(`s':armstate`,`s':armstate`) THEN
      SPEC_TAC(`s:armstate`,`s:armstate`) THEN
      S2N_KS_RECV_KEEPS_TAC;
      ALL_TAC]);;

let S2N_KS_RECV_ENSURES_KEEP = prove
 (`!(P:armstate->bool) Q Q' C J.
     (!s s'. J s /\ C s s' ==> J s') /\ (!s. P s ==> J s) /\
     (!s. Q' s /\ J s ==> Q s) /\ ensures arm P Q' C
     ==> ensures arm P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:armstate`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  ASM_MESON_TAC[]);;

let S2N_KS_RECV_WHILE = prove
 (`!k (P:num->armstate->bool) Q C.
     C ,, C = C /\
     (!i. i < k ==> ensures arm (P i) (P(i + 1)) C) /\
     ensures arm (P k) Q C
     ==> ensures arm (P 0) Q C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j <= k ==> ensures arm (P(k - j)) Q C`
   (MP_TAC o SPEC `k:num`) THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[SUB_0]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `SUC j <= k` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    EXISTS_TAC `(P:num->armstate->bool)(k - SUC j + 1)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `SUC j <= k` THEN
      ARITH_TAC;
      SUBGOAL_THEN `k - SUC j + 1 = k - j` SUBST1_TAC THENL
       [UNDISCH_TAC `SUC j <= k` THEN ARITH_TAC; ASM_REWRITE_TAC[]]];
    REWRITE_TAC[SUB_REFL; LE_REFL]]);;

let s2n_ks_recv_is_tables t =
  try fst(dest_const(fst(strip_comb t))) = "s2n_ks_recv_tables"
  with Failure _ -> false;;

(* KEEP_TAC removes the conjunct of the tables from the postcondition of    *)
(* the goal, which the frame keeps ("keepJ")                                *)
let S2N_KS_RECV_KEEP_TAC =
  W(fun (asl,w) ->
    let ensc,c = dest_comb w in
    let ensp,q = dest_comb ensc in
    let sv,body = dest_abs q in
    let cs = conjuncts body in
    let jt = find s2n_ks_recv_is_tables cs in
    let cs' = filter (not o s2n_ks_recv_is_tables) cs in
    let q' = mk_abs(sv,list_mk_conj cs') in
    let jl = mk_abs(sv,jt) in
    MATCH_MP_TAC S2N_KS_RECV_ENSURES_KEEP THEN
    EXISTS_TAC q' THEN EXISTS_TAC jl THEN
    REPEAT CONJ_TAC THENL
     [BETA_TAC THEN USE_THEN "keepJ" MATCH_ACCEPT_TAC;
      GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[s2n_ks_recv_tables] THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

let S2N_KS_RECV_KEEPJ_TAC =
  let nj = `!j. j < nc
                ==> ALL (nonoverlapping (word_add carr (word(8 * j)),8))
                        [conn:int64,4280; stackpointer:int64,2464;
                         tlsb:int64,36; extension:int64,40; lr:int64,ll] /\
                    ALL (nonoverlapping ((cp:num->int64) j,17))
                        [conn:int64,4280; stackpointer:int64,2464;
                         tlsb:int64,36; extension:int64,40; lr:int64,ll]`
  and nk = `!j. j < nk
                ==> ALL (nonoverlapping (word_add garr (word(8 * j)),8))
                        [conn:int64,4280; stackpointer:int64,2464;
                         tlsb:int64,36; extension:int64,40; lr:int64,ll] /\
                    ALL (nonoverlapping ((kg:num->int64) j,40))
                        [conn:int64,4280; stackpointer:int64,2464;
                         tlsb:int64,36; extension:int64,40; lr:int64,ll] /\
                    (~((kcv:num->int64) j = word 0) /\
                     ~((kkm:num->int64) j = word 0)
                     ==> ALL (nonoverlapping (word_add (kkm j) (word 8),8))
                             [conn:int64,4280; stackpointer:int64,2464;
                              tlsb:int64,36; extension:int64,40;
                              lr:int64,ll] /\
                         ALL (nonoverlapping (word_add (kcv j) (word 16),1))
                             [conn:int64,4280; stackpointer:int64,2464;
                              tlsb:int64,36; extension:int64,40;
                              lr:int64,ll])` in
  SUBGOAL_THEN nj (LABEL_TAC "nj") THENL
   [REWRITE_TAC[ALL] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) && free_in `carr:int64` (concl th) &&
         not(free_in `read:(armstate,int64)component->armstate->int64`
               (concl th))
      then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < nc`))
      else failwith "") THEN
    DISCH_THEN(fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN nk (LABEL_TAC "nk") THENL
   [REWRITE_TAC[ALL] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) && free_in `garr:int64` (concl th) &&
         not(free_in `read:(armstate,int64)component->armstate->int64`
               (concl th))
      then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < nk`))
      else failwith "") THEN
    DISCH_THEN(fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let c = rand w in
    let jt s = list_mk_comb(`s2n_ks_recv_tables`,
      [`nc:num`; `carr:int64`; `cp:num->int64`; `cid:num->int16`;
       `csz:num->byte`; `nk:num`; `garr:int64`; `kg:num->int64`;
       `kid:num->int16`; `kcv:num->int64`; `kkm:num->int64`;
       `knid:num->int32`; `kfirst:num->byte`; `kcs:num->byte`;
       `kpk:num->int16`; s]) in
    let tm = list_mk_forall([`s:armstate`; `s':armstate`],
      mk_imp(mk_conj(jt `s:armstate`,
                     list_mk_comb(c,[`s:armstate`; `s':armstate`])),
             jt `s':armstate`)) in
    SUBGOAL_THEN tm (LABEL_TAC "keepJ") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`nc:num`; `carr:int64`; `cp:num->int64`; `cid:num->int16`;
        `csz:num->byte`; `nk:num`; `garr:int64`; `kg:num->int64`;
        `kid:num->int16`; `kcv:num->int64`; `kkm:num->int64`;
        `knid:num->int32`; `kfirst:num->byte`; `kcs:num->byte`;
        `kpk:num->int16`;
        `conn:int64`; `4280`; `stackpointer:int64`; `2464`; `tlsb:int64`;
        `36`; `extension:int64`; `40`; `lr:int64`; `ll:num`;
        `s:armstate`; `s':armstate`]
       S2N_KS_RECV_TABLES_KEEP) THEN
      CONJ_TAC THENL
       [USE_THEN "frame" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The predicates of the main loop.                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_recv_q cs =
  parse_term ("\\s. " ^ String.concat " /\\ " cs);;

let s2n_ks_recv_inv v cs =
  parse_term ("\\" ^ v ^ " s. " ^ String.concat " /\\ " cs);;

let s2n_ks_recv_wp n inv =
  let v,b = dest_abs inv in
  let sv,bb = dest_abs b in
  mk_abs(v,mk_abs(sv,
    mk_conj(`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`,
            mk_conj(mk_eq(`read PC s`,
                          mk_comb(`word:num->int64`,
                                  mk_binop `(+):num->num->num` `pc:num`
                                    (mk_small_numeral n))),
                    bb))));;

let s2n_ks_recv_at inv n =
  let v,b = dest_abs inv in vsubst [n,v] b;;

let s2n_ks_recv_off i =
  "LENGTH(tls_list tls_key_share_entry (SUB_LIST(0," ^ i ^
  ") (es:(int16#byte list)list)))";;

let s2n_ks_recv_ccf i =
  "s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc0 (SUB_LIST(0," ^
  i ^ ") (es:(int16#byte list)list))";;

let s2n_ks_recv_kst i =
  "s2n_key_share_kem_gcc13_O2 (word (pc + 1017488)) nk kg ka kid kcv kkm " ^
  "kfirst kcs kpk kslot pv kv (ck0,ckm0,ckc0) (SUB_LIST(0," ^ i ^
  ") (es:(int16#byte list)list))";;

let s2n_ks_recv_common =
 ["read SP s = word_add stackpointer (word 2160)";
  "read X29 s = word_add stackpointer (word 2160)";
  "read X19 s = conn";
  "read X21 s = extension";
  "read (memory :> bytes64 (word_add stackpointer (word 2160))) s = x29_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2168))) s = " ^
  "returnaddress";
  "read (memory :> bytes64 (word_add stackpointer (word 2176))) s = x19_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2184))) s = x20_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2192))) s = x21_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2200))) s = x22_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2208))) s = x23_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2216))) s = x24_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2224))) s = x25_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2232))) s = x26_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2240))) s = x27_init";
  "read (memory :> bytes64 (word_add stackpointer (word 2248))) s = x28_init";
  "read (memory :> bytes64 (word_add conn (word 8))) s = config";
  "read (memory :> bytes64 (word_add conn (word 16))) s = override";
  "read (memory :> bytes8 (word_add conn (word 163))) s = actual";
  "read (memory :> bytes32 (word_add conn (word 92))) s = mode";
  "read (memory :> bytes8 (word_add conn (word 161))) s = cv";
  "read (memory :> bytes8 (word_add conn (word 162))) s = sv";
  "read (memory :> bytes32 (word_add conn (word 2028))) s = htype";
  "read (memory :> bytes32 (word_add conn (word 2060))) s = sm";
  "read (memory :> bytes32 (word_add conn (word 4120))) s = eds";
  "read (memory :> bytes64 (word_add conn (word 616))) s = cslot 0";
  "read (memory :> bytes64 (word_add conn (word 624))) s = cslot 1";
  "read (memory :> bytes64 (word_add conn (word 632))) s = cslot 2";
  "read (memory :> bytes64 (word_add conn (word 640))) s = cslot 3";
  "read (memory :> bytes64 (word_add conn (word 872))) s = kslot 0";
  "read (memory :> bytes64 (word_add conn (word 880))) s = kslot 1";
  "read (memory :> bytes64 (word_add conn (word 888))) s = kslot 2";
  "read (memory :> bytes64 (word_add conn (word 896))) s = kslot 3";
  "read (memory :> bytes64 (word_add config (word 96))) s = cpolicy";
  "read (memory :> bytes64 (word_add policy (word 40))) s = ep";
  "read (memory :> bytes64 (word_add policy (word 16))) s = kp";
  "read (memory :> bytes8 ep) s = word nc";
  "read (memory :> bytes64 (word_add ep (word 8))) s = carr";
  "read (memory :> bytes8 (word_add kp (word 16))) s = word nk";
  "read (memory :> bytes64 (word_add kp (word 24))) s = garr";
  "read (memory :> bytes64 extension) s = bdata";
  "read (memory :> bytes32 (word_add extension (word 8))) s = bsize";
  "read (memory :> bytes32 (word_add extension (word 28))) s = wc";
  "read (memory :> bytelist (word_add bdata (word (val (rc:int32))), " ^
  "val wc - val rc)) s = l";
  "read (memory :> bytes64 (word (pc + 1047856))) s = tga";
  "read (memory :> bytes64 (word (pc + 1047848))) s = mmf";
  "read (memory :> bytes64 (word (pc + 1048120))) s = word (pc + 1017552)";
  "read (memory :> bytes64 (word (pc + 1048144))) s = word (pc + 1017488)";
  "read (memory :> bytes8 (word (pc + 1147304))) s = word 0";
  "read (memory :> bytes (ea,el)) s = ev"];;

let s2n_ks_recv_tables_tm =
  "s2n_ks_recv_tables nc carr cp cid csz nk garr kg kid kcv kkm knid " ^
  "kfirst kcs kpk s";;

let s2n_ks_recv_loop_regs =
 ["read X20 s = word_add conn (word 616)";
  "read X22 s = word_add conn (word 872)";
  "read X26 s = word_add stackpointer (word 2284)";
  "read (memory :> bytes64 (word_add stackpointer (word 2256))) s = " ^
  "word_add stackpointer (word 2286)"];;

let s2n_ks_recv_kept i =
 ["read (memory :> bytes64 (word_add conn (word 648))) s = " ^
  s2n_ks_recv_ccf i;
  "read (memory :> bytes64 (word_add conn (word 768))) s = FST(" ^
  s2n_ks_recv_kst i ^ ")";
  "read (memory :> bytes64 (word_add conn (word 776))) s = FST(SND(" ^
  s2n_ks_recv_kst i ^ "))";
  "read (memory :> bytes64 (word_add conn (word 856))) s = SND(SND(" ^
  s2n_ks_recv_kst i ^ "))"];;

let s2n_ks_recv_cursor i =
  "read (memory :> bytes32 (word_add extension (word 24))) s = " ^
  "word(val (rc:int32) + 2 + " ^ s2n_ks_recv_off i ^ ")";;

(* At the head of the main loop (0x411f0), before the entry i *)
let s2n_ks_recv_INV =
  s2n_ks_recv_inv "i"
   (s2n_ks_recv_common @ s2n_ks_recv_loop_regs @
    ["read X23 s = word i"; s2n_ks_recv_cursor "i"] @
    s2n_ks_recv_kept "i" @ [s2n_ks_recv_tables_tm]);;

let S2N_KS_RECV_BYTES32_16 = prove
 (`!(a:int64) n s.
     read (memory :> bytes32 a) s = word n /\ n < 65536
     ==> read (memory :> bytes16 a) s = word n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; bytes16; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `4`; `read memory s`] READ_BYTES_BOUND) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `read (bytes(a:int64,4)) (read memory s) = n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int32->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n < 65536` THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `x MOD p = x ==> x MOD p = n ==> x = n`) THEN
    MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC
     `read (bytes(a:int64,4)) (read memory s) < 2 EXP (8 * 4)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `4`; `2`; `read memory s`] READ_BYTES_MOD) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `n < 65536` THEN ARITH_TAC);;

let S2N_KS_RECV_COUNT_STEP = prove
 (`!i. i + 1 < 65536
       ==> word_zx(word_and
                    (word_zx(word_zx(word_add (word_zx(word i:int64):int32)
                                              (word 1)):int64):int32)
                    (word 65535)):int64 = word(i + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[ARITH_RULE `65535 = 2 EXP 16 - 1`; VAL_WORD_AND_MASK_WORD;
              VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN
   `i MOD 2 EXP 64 = i /\ i MOD 2 EXP 32 = i /\ 1 MOD 2 EXP 32 = 1 /\
    (i + 1) MOD 2 EXP 32 = i + 1 /\ (i + 1) MOD 2 EXP 64 = i + 1 /\
    (i + 1) MOD 2 EXP 16 = i + 1`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `i + 1 < 65536` THEN ARITH_TAC);;

let S2N_KS_RECV_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_KS_RECV_ZX_ZX_16 = prove
 (`!x:int16. word_zx(word_zx x:int32):int64 = word_zx x`,
  GEN_TAC THEN MATCH_MP_TAC S2N_KS_RECV_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The predicates of an iteration for the entry i (with cur its cursor).     *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_recv_g i = "FST(EL " ^ i ^ " (es:(int16#byte list)list))";;

let s2n_ks_recv_k i = "SND(EL " ^ i ^ " (es:(int16#byte list)list))";;

let s2n_ks_recv_len i = "LENGTH(" ^ s2n_ks_recv_k i ^ ")";;

(* The share's stuffer at sp + 2320 (its blob at sp + 2296)                 *)
let s2n_ks_recv_x27 = ["read X27 s = word_zx (" ^ s2n_ks_recv_g "i" ^ ")"];;

let s2n_ks_recv_share =
 ["read X24 s = word_add stackpointer (word 2320)";
  "read (memory :> bytes16 (word_add stackpointer (word 2284))) s = " ^
  s2n_ks_recv_g "i";
  "read (memory :> bytes64 (word_add stackpointer (word 2320))) s = " ^
  "word_add bdata (word(val (cur:int32) + 4))";
  "read (memory :> bytes32 (word_add stackpointer (word 2328))) s = " ^
  "word(" ^ s2n_ks_recv_len "i" ^ ")";
  "read (memory :> bytes16 (word_add stackpointer (word 2328))) s = " ^
  "word(" ^ s2n_ks_recv_len "i" ^ ")";
  "read (memory :> bytes32 (word_add stackpointer (word 2348))) s = " ^
  "word(" ^ s2n_ks_recv_len "i" ^ ")";
  "read (memory :> bytelist (word_add bdata (word(val (cur:int32) + 4)), " ^
  s2n_ks_recv_len "i" ^ ")) s = " ^ s2n_ks_recv_k "i"];;

let s2n_ks_recv_iter =
  ["read X23 s = word(i + 1)"; s2n_ks_recv_cursor "(i + 1)"];;

(* At 0x41294, after the ECC preferences *)
let s2n_ks_recv_B1 =
  s2n_ks_recv_q
   (s2n_ks_recv_common @ s2n_ks_recv_loop_regs @ s2n_ks_recv_iter @
    s2n_ks_recv_kept "i" @ s2n_ks_recv_share @ s2n_ks_recv_x27 @
    ["read X25 s = word_add stackpointer (word 2288)";
     "read X0 s = ep";
     "read (memory :> bytes64 (word_add stackpointer (word 2288))) s = ep";
     "read (memory :> bytes32 (word_add stackpointer (word 2344))) s = " ^
     "word 0";
     s2n_ks_recv_tables_tm]);;

(* At 0x41350, after the curves: the curve kept for the first i + 1        *)
(* entries; the stuffer is unread unless the share was parsed as a curve's *)
let s2n_ks_recv_B2 =
  s2n_ks_recv_q
   (s2n_ks_recv_common @ s2n_ks_recv_loop_regs @ s2n_ks_recv_iter @
    ["read (memory :> bytes64 (word_add conn (word 648))) s = " ^
     s2n_ks_recv_ccf "(i + 1)"] @
    tl(s2n_ks_recv_kept "i") @ s2n_ks_recv_share @
    ["read X25 s = word_add stackpointer (word 2288)";
     "((!j. j < nc ==> ~((cid:num->int16) j = " ^ s2n_ks_recv_g "i" ^ ")) " ^
     "==> read (memory :> bytes32 (word_add stackpointer (word 2344))) s = " ^
     "word 0)";
     s2n_ks_recv_tables_tm]);;

(* ------------------------------------------------------------------------- *)
(* Facts for the entry i, before the iteration.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_BODY_SETUP_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`;
                `i:num`] S2N_KS_RECV_ENTRY_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
    LENGTH(SND(EL i es)) <= val(wc:int32) /\
    i + 1 < 65536`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
       LENGTH(SND(EL i es)) <= LENGTH(l:byte list)`;
      `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) <= val(wc:int32)`; `i < LENGTH(es:(int16#byte list)list)`;
      `LENGTH(es:(int16#byte list)list) < 16384`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `cur:int32 = word(val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
                      (SUB_LIST(0,i) (es:(int16#byte list)list))))` THEN
  SUBGOAL_THEN
   `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (SUB_LIST(0,i) (es:(int16#byte list)list))) = val(cur:int32)`
  ASSUME_TAC THENL
   [EXPAND_TAC "cur" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
       LENGTH(SND(EL i es)) <= val(wc:int32)`;
      `val(wc:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_add (word_add (cur:int32) (word 4))
      (word(LENGTH(SND(EL i (es:(int16#byte list)list))))) =
    word(val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (SUB_LIST(0,i + 1) es)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `LENGTH(tls_list tls_key_share_entry
        (SUB_LIST(0,i + 1) (es:(int16#byte list)list)))`
      then REWRITE_TAC[th] else failwith "") THEN
    EXPAND_TAC "cur" THEN REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC];
    ALL_TAC];;

(* The search of the curves: at 0x412d4 with the index j *)
let s2n_ks_recv_EC =
  s2n_ks_recv_inv "j"
   (s2n_ks_recv_common @ s2n_ks_recv_loop_regs @ s2n_ks_recv_iter @
    s2n_ks_recv_kept "i" @ s2n_ks_recv_share @ s2n_ks_recv_x27 @
    ["read X25 s = word_add stackpointer (word 2288)";
     "read (memory :> bytes32 (word_add stackpointer (word 2344))) s = " ^
     "word 0";
     "read X2 s = word j"; "read X3 s = carr"; "read X4 s = word nc";
     s2n_ks_recv_tables_tm]);;

(* ------------------------------------------------------------------------- *)
(* The first index of a search, and the steps of the folds for the entry i.  *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_FIRST_INDEX = prove
 (`!n P m. s2n_key_share_first_gcc13_O2 n P = m
           ==> m <= n /\ (!j. j < m ==> ~P j) /\ (m < n ==> P m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_key_share_first_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[MINIMAL]) THEN
    MESON_TAC[LT_IMP_LE; LT_TRANS];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    MESON_TAC[LE_REFL; LT_REFL]]);;

let S2N_KS_RECV_CURVE_STEP = prove
 (`!nc cp cid csz cslot pv cc0 (es:(int16#byte list)list) i.
     i < LENGTH es
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc0
          (SUB_LIST(0,i + 1) es) =
         s2n_key_share_curve_step_gcc13_O2 nc cp cid csz cslot pv
          (s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc0
            (SUB_LIST(0,i) es))
          (FST(EL i es),SND(EL i es))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP S2N_KS_RECV_SUB_LIST_SUC) THEN
  REWRITE_TAC[S2N_KS_RECV_CURVE_APPEND; s2n_key_share_curve_gcc13_O2]);;

let S2N_KS_RECV_KEM_STEP = prove
 (`!none nk kg ka kid kcv kkm kfirst kcs kpk kslot pv kv st
    (es:(int16#byte list)list) i.
     i < LENGTH es
     ==> s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk
          kslot pv kv st (SUB_LIST(0,i + 1) es) =
         s2n_key_share_kem_step_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs
          kpk kslot pv kv
          (s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs
            kpk kslot pv kv st (SUB_LIST(0,i) es))
          (FST(EL i es),SND(EL i es))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP S2N_KS_RECV_SUB_LIST_SUC) THEN
  REWRITE_TAC[S2N_KS_RECV_KEM_APPEND; s2n_key_share_kem_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* The curves for the entry i.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_ZX8 = prove
 (`!n. n < 256
       ==> word_zx(word n:byte):int32 = word n /\
           word_zx(word n:byte):int64 = word n /\
           word_zx(word n:int32):int64 = word n /\
           word_zx(word n:int64):int32 = word n /\
           val(word n:byte) = n /\ val(word n:int32) = n /\
           val(word n:int64) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `n < 256` THEN ARITH_TAC);;

let s2n_ks_recv_cci = parse_term(s2n_ks_recv_ccf "i");;

let s2n_ks_recv_gi = parse_term(s2n_ks_recv_g "i");;

let s2n_ks_recv_ki = parse_term(s2n_ks_recv_k "i");;

let s2n_ks_recv_P1 =
  mk_abs(`j:num`,
    mk_disj(mk_eq(`(cp:num->int64) j`,s2n_ks_recv_cci),
            mk_conj(`~((cslot:num->int64) j = word 0)`,
                    mk_eq(`(cid:num->int16) j`,s2n_ks_recv_gi))));;

let S2N_KS_RECV_ECC_SETUP_TAC =
  ABBREV_TAC (mk_eq(`m1:num`,
    list_mk_comb(`s2n_key_share_first_gcc13_O2`,[`nc:num`; s2n_ks_recv_P1])))
  THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_KS_RECV_FIRST_INDEX o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `m1:num`)) THEN
  BETA_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nc:num`; `cp:num->int64`; `cid:num->int16`;
                 `csz:num->byte`; `cslot:num->int64`;
                 `pv:int64->byte list->bool`; `cc0:int64`;
                 `es:(int16#byte list)list`; `i:num`]
         S2N_KS_RECV_CURVE_STEP) THEN
  ASM_REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `nc < 256` ASSUME_TAC THENL
   [UNDISCH_TAC `nc <= 4` THEN ARITH_TAC; ALL_TAC];;

let s2n_ks_recv_zx8nc =
  MP (SPEC `nc:num` S2N_KS_RECV_ZX8) (ASSUME `nc < 256`);;

(* The facts of the tables at the numeral index j of the curves *)
let S2N_KS_RECV_INST_CP_TAC j lth =
  let jt = mk_small_numeral j in
  FIRST_ASSUM(fun th ->
    if s2n_ks_recv_is_tables (concl th) &&
       free_in `s0:armstate` (concl th) then
     let th' = CONJUNCT1(REWRITE_RULE[s2n_ks_recv_tables] th) in
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[WORD_ADD_0]
        (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC jt th') lth))))
    else failwith "S2N_KS_RECV_INST_CP_TAC") THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && free_in `cp:num->int64` (concl th) &&
       free_in `carr:int64` (concl th) && free_in `word 0:int64` (concl th) &&
       not(free_in `read:(armstate,int64)component->armstate->int64`
             (concl th))
    then STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
           (REWRITE_RULE[ALL] (MP (SPEC jt th) lth)))
    else failwith "S2N_KS_RECV_INST_CP_TAC 2");;

let s2n_ks_recv_wpEC = s2n_ks_recv_wp 0x412d4 s2n_ks_recv_EC;;

let S2N_KS_RECV_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_KS_RECV_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_KS_RECV_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_KS_RECV_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_KS_RECV_RUN_TAC: TLS variable")
              | None -> failwith "S2N_KS_RECV_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_KS_RECV_CMP16 = prove
 (`!a b:int16.
     val(word_sub (word_zx(word_zx(word_zx a:int32):int64):int32)
                  (word_zx(word_zx b:int64):int32)) = 0 <=> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `a:int16` VAL_BOUND) THEN MP_TAC(ISPEC `b:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x < 2 EXP 16 ==> x MOD 2 EXP 32 = x /\ x MOD 2 EXP 64 = x`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `x < 2 EXP 16` THEN ARITH_TAC);;

let S2N_KS_RECV_WORD_EQ_SMALL = prove
 (`!a b. a < 256 /\ b < 256 ==> (word a:int64 = word b <=> a = b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `a MOD 2 EXP 64 = a /\ b MOD 2 EXP 64 = b`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MAP_EVERY UNDISCH_TAC [`a < 256`; `b < 256`] THEN ARITH_TAC);;

(* PC resolution with the numeral words and numbers evaluated *)
let S2N_KS_RECV_PCN_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV))) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

(* Resolving a branch: the first rewrite list that turns the PC into a     *)
(* single value                                                            *)
let S2N_KS_RECV_PCRES_TAC thss =
  let pcfact (asl,w) =
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct) asl) in
  let resolved = W(fun g -> if is_cond(rand(concl(pcfact g))) then
                              FAIL_TAC "unresolved" else ALL_TAC) in
  W(fun g -> if is_cond(rand(concl(pcfact g)))
             then FIRST (map (fun ths -> S2N_PC_TAC ths THEN resolved) thss @
                         map (fun ths -> S2N_KS_RECV_PCN_TAC ths THEN resolved)
                             thss)
             else FAIL_TAC "no branch");;

let S2N_KS_RECV_RUNSUB_TAC subs stops thss =
  let run = S2N_KS_RECV_RUN_TAC (s2n_ks_recv_ex,subs,stops) in
  let pccond (asl,w) =
    try let pct = mk_comb(`read PC:armstate->int64`,rand w) in
        is_cond(rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl))))
    with Failure _ -> false in
  let rec runs g =
    (run THEN W(fun g' -> if pccond g'
                          then S2N_KS_RECV_PCRES_TAC thss THEN runs
                          else ALL_TAC)) g in
  runs;;

let S2N_KS_RECV_RUNS_TAC stops thss = S2N_KS_RECV_RUNSUB_TAC [] stops thss;;

let s2n_ks_recv_ecc_thss =
  [[S2N_KS_RECV_CMP16]; [VAL_EQ_0; WORD_SUB_EQ_0]];;

(* An iteration of the search of the curves at the numeral index j that    *)
(* does not stop                                                           *)
let S2N_KS_RECV_ECC_ITER_TAC j =
  let jt = mk_small_numeral j and j1 = mk_small_numeral (j + 1) in
  let run = S2N_KS_RECV_RUNS_TAC [0x412d4; 0x41350; 0x41340]
              s2n_ks_recv_ecc_thss in
  S2N_KS_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` jt `nc:num`) ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = mk_binop `(<):num->num->bool`
                   (mk_binop `(+):num->num->num` jt `1`) `nc:num`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`word:num->int64`,j1),`word nc:int64`)))
  ASSUME_TAC THENL
   [MP_TAC(SPECL [j1; `nc:num`] S2N_KS_RECV_WORD_EQ_SMALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
    THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = mk_binop `(<):num->num->bool`
                   (mk_binop `(+):num->num->num` jt `1`) `nc:num`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_INST_CP_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nc:num`)) THEN
  FIRST_X_ASSUM(fun th -> if is_neg(concl th) && is_disj(dest_neg(concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[DE_MORGAN_THM] th))
    else failwith "") THEN
  ASM_CASES_TAC (mk_eq(mk_comb(`cslot:num->int64`,jt),`word 0:int64`)) THENL
   [ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN run THEN S2N_FINAL_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN run THEN S2N_FINAL_TAC];;

(* nonoverlapping (r,n) (B,M) for the regions B of the frame, from the     *)
(* facts about an enclosing region of r                                    *)
let s2n_ks_recv_frame_regions =
  [`conn:int64,4280`; `stackpointer:int64,2464`; `tlsb:int64,36`;
   `extension:int64,40`; `lr:int64,ll:num`];;

let S2N_KS_RECV_SEP_TAC rs =
  MAP_EVERY (fun (r,n) ->
    MAP_EVERY (fun b ->
      let tm = list_mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                            [mk_pair(r,mk_small_numeral n); b]) in
      SUBGOAL_THEN tm ASSUME_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE S2N_KS_RECV_SUBREGION_TAC; ALL_TAC])
     s2n_ks_recv_frame_regions) rs;;

(* The facts of the tables at the index jt (a term) of the curves *)
let S2N_KS_RECV_INST_CPT_TAC jt lth =
  FIRST_ASSUM(fun th ->
    if s2n_ks_recv_is_tables (concl th) &&
       free_in `s0:armstate` (concl th) then
     let th' = CONJUNCT1(REWRITE_RULE[s2n_ks_recv_tables] th) in
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[WORD_ADD_0]
        (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC jt th') lth))))
    else failwith "S2N_KS_RECV_INST_CPT_TAC") THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && free_in `cp:num->int64` (concl th) &&
       free_in `carr:int64` (concl th) && free_in `word 0:int64` (concl th) &&
       not(free_in `read:(armstate,int64)component->armstate->int64`
             (concl th))
    then STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
           (REWRITE_RULE[ALL] (MP (SPEC jt th) lth)))
    else failwith "S2N_KS_RECV_INST_CPT_TAC 2");;

let s2n_ks_recv_M1 =
  s2n_ks_recv_q
   (s2n_ks_recv_common @ s2n_ks_recv_loop_regs @ s2n_ks_recv_iter @
    s2n_ks_recv_kept "i" @ s2n_ks_recv_share @
    ["read X25 s = word_add stackpointer (word 2288)";
     "read (memory :> bytes32 (word_add stackpointer (word 2344))) s = " ^
     "word 0";
     "read X1 s = (cp:num->int64) m1";
     "read X28 s = word_add conn (word 512)";
     s2n_ks_recv_tables_tm]);;

let S2N_KS_RECV_NUM_SPLIT_TAC v n =
  (* v < n (a numeral) known: split v into its values *)
  let vs = map (fun k -> mk_eq(v,mk_small_numeral k)) (0--(n-1)) in
  SUBGOAL_THEN (list_mk_disj vs) MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = mk_binop `(<):num->num->bool` v (mk_small_numeral n))) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC;;

let s2n_ks_recv_ecc_run =
  S2N_KS_RECV_RUNS_TAC [0x412d4; 0x41350; 0x41340] s2n_ks_recv_ecc_thss;;

(* The search stops at the curve kept, at the numeral index j *)
let S2N_KS_RECV_ECC_STOP_TAC j =
  let jt = mk_small_numeral j in
  S2N_KS_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_INST_CP_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nc:num`)) THEN
  SUBGOAL_THEN (mk_neg(mk_eq(s2n_ks_recv_cci,`word 0:int64`))) ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      mk_neg(mk_eq(mk_comb(`cp:num->int64`,jt),`word 0:int64`)))) THEN
    FIRST_ASSUM(fun th -> if concl th =
      mk_eq(mk_comb(`cp:num->int64`,jt),s2n_ks_recv_cci)
      then REWRITE_TAC[th] else failwith "");
    ALL_TAC] THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN s2n_ks_recv_ecc_run THEN
  S2N_FINAL_TAC;;

(* The search finds the curve with the code at the numeral index j *)
let S2N_KS_RECV_ECC_MATCH_TAC j =
  let jt = mk_small_numeral j in
  S2N_KS_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_INST_CP_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nc:num`)) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN s2n_ks_recv_ecc_run THEN
  S2N_FINAL_TAC;;

(* No curve has the code: the last iteration, at nc - 1 = j *)
let S2N_KS_RECV_ECC_NOMATCH_TAC n =
  let j = n - 1 in
  let jt = mk_small_numeral j and nt = mk_small_numeral n in
  S2N_KS_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` jt nt) ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      free_in `cslot:num->int64` (concl th) &&
      not(free_in `read:(armstate,int64)component->armstate->int64`
            (concl th)) &&
      not(free_in `m1:num` (concl th))
    then ASSUME_TAC(MP (SPEC jt th)
                       (ASSUME(mk_binop `(<):num->num->bool` jt nt)))
    else failwith "NOMATCH") THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_INST_CP_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt nt)) THEN
  FIRST_X_ASSUM(fun th -> if is_neg(concl th) && is_disj(dest_neg(concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[DE_MORGAN_THM] th))
    else failwith "") THEN
  ASM_CASES_TAC (mk_eq(mk_comb(`cslot:num->int64`,jt),`word 0:int64`)) THENL
   [ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN s2n_ks_recv_ecc_run THEN
    S2N_FINAL_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN s2n_ks_recv_ecc_run THEN
    S2N_FINAL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The parsing of the share for the curve matched (m1), and the end of the   *)
(* search of the curves.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_SP_BOUND = prove
 (`!sp:int64 k. 2464 <= val(word_add sp (word 2464)) /\ k <= 2464
                ==> k <= val(word_add sp (word k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ 2464 MOD 2 EXP 64 = 2464`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `k <= 2464` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + 2464 < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + k) MOD 2 EXP 64 = val sp + k`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MAP_EVERY UNDISCH_TAC [`val(sp:int64) + 2464 < 2 EXP 64`; `k <= 2464`]
      THEN ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `2464 <= (val(sp:int64) + 2464) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + 2464) MOD 2 EXP 64 = (val sp + 2464) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    MAP_EVERY UNDISCH_TAC [`~(val(sp:int64) + 2464 < 2 EXP 64)`;
                           `val(sp:int64) < 2 EXP 64`] THEN ARITH_TAC;
    MAP_EVERY UNDISCH_TAC [`val(sp:int64) < 2 EXP 64`] THEN ARITH_TAC]);;

let S2N_KS_RECV_CMP_LEN8 = prove
 (`!n (b:byte).
     n < 65536
     ==> (val(word_sub (word_zx(word_zx(word n:int32):int64):int32)
                       (word_zx(word_zx(word_zx b:int32):int64):int32)) = 0 <=>
          val b = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32;
              DIMINDEX_64] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!x. x < 65536 ==> x MOD 2 EXP 32 = x /\ x MOD 2 EXP 64 = x`
   (fun th -> SUBGOAL_THEN `val(b:byte) < 65536` ASSUME_TAC THENL
     [UNDISCH_TAC `val(b:byte) < 2 EXP 8` THEN ARITH_TAC;
      ASM_SIMP_TAC[th]]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `x < 65536` THEN ARITH_TAC;
    ARITH_TAC]);;

let s2n_ks_recv_pecc_tac = s2n_ks_recv_sim
  S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`word_add stackpointer (word 2320):int64`; `(cp:num->int64) m1`;
   `word_add stackpointer (word 2360):int64`;
   `word_add bdata (word(val(cur:int32) + 4)):int64`; `word 0:int32`;
   `word(LENGTH(SND(EL i (es:(int16#byte list)list)))):int32`;
   `(csz:num->byte) m1`; `SND(EL i (es:(int16#byte list)list))`;
   `pv:int64->byte list->bool`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `lr:int64`;
   `ll:num`];;

let s2n_ks_recv_pfree_tac = s2n_ks_recv_sim
  (REWRITE_RULE[s2n_client_key_share_params_free_contract_gcc13_O2]
    (ASSUME `s2n_client_key_share_params_free_contract_gcc13_O2 pc 2048 tga
              tlsb ea el ev lr ll`))
  [`read X0 s`; `read X30 s`; `read SP s`];;

let s2n_ks_recv_pecc_subs =
  [layout "s2n_client_key_share_parse_ecc", s2n_ks_recv_pecc_tac;
   layout "s2n_ecc_evp_params_free", s2n_ks_recv_pfree_tac];;

let s2n_ks_recv_pecc_thss =
  [[GEN `b:byte` (MP (SPECL [`LENGTH(SND(EL i (es:(int16#byte list)list)))`;
                              `b:byte`] S2N_KS_RECV_CMP_LEN8)
       (ASSUME `LENGTH(SND(EL i (es:(int16#byte list)list))) < 65536`))];
   [VAL_EQ_0; WORD_SUB_EQ_0]];;

(* The data of the share are not NULL *)
let S2N_KS_RECV_DATA_NZ_TAC =
  SUBGOAL_THEN `~(word_add bdata (word(val(cur:int32) + 4)):int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KS_RECV_ADD_NONZERO THEN
    EXISTS_TAC `val(bsize:int32) + 1` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(bdata:int64) + val(bsize:int32) < 2 EXP 64`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
       LENGTH(SND(EL i es)) <= val(wc:int32)`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list))) = val(cur:int32)`;
      `val(wc:int32) <= val(bsize:int32)`] THEN
    ARITH_TAC;
    ALL_TAC];;

let S2N_KS_RECV_ECC_PARSE_TAC =
  let runs = S2N_KS_RECV_RUNSUB_TAC s2n_ks_recv_pecc_subs [0x41350]
               s2n_ks_recv_pecc_thss in
  SUBGOAL_THEN
   (mk_neg(mk_forall(`j:num`,mk_imp(`j < nc`,
      mk_neg(mk_eq(`(cid:num->int16) j`,s2n_ks_recv_gi))))))
  ASSUME_TAC THENL
   [REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `m1:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_KS_RECV_DATA_NZ_TAC THEN
  S2N_KS_RECV_KEEP_TAC THEN
  ASM_CASES_TAC (mk_eq(`val((csz:num->byte) m1)`,
                       mk_comb(`LENGTH:byte list->num`,s2n_ks_recv_ki))) THENL
   [ASM_CASES_TAC (list_mk_comb(`pv:int64->byte list->bool`,
                     [`(cp:num->int64) m1`; s2n_ks_recv_ki])) THEN
    ENSURES_INIT_TAC "s0" THEN
    S2N_KS_RECV_ENTRY_FACTS_TAC "s0" `i:num` `cur:int32` THEN
    S2N_KS_RECV_INST_CPT_TAC `m1:num` (ASSUME `m1 < nc`) THEN
    S2N_KS_RECV_SEP_TAC [`word_add ((cp:num->int64) m1) (word 16)`,1] THEN
    ASSUME_TAC(SPEC (mk_comb(`LENGTH:byte list->num`,s2n_ks_recv_ki))
      (ARITH_RULE `!n. 0 + n <= n /\ n <= n`)) THEN
    ASSUME_TAC WORD_ADD_0 THEN
    ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN runs THEN S2N_FINAL_TAC;
    ENSURES_INIT_TAC "s0" THEN
    S2N_KS_RECV_ENTRY_FACTS_TAC "s0" `i:num` `cur:int32` THEN
    S2N_KS_RECV_INST_CPT_TAC `m1:num` (ASSUME `m1 < nc`) THEN
    ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN runs THEN S2N_FINAL_TAC];;

let S2N_KS_RECV_ECC_ITERS_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j < m1 /\ j + 1 < nc` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`j < (if m1 < nc then m1 else nc - 1)`;
                           `m1 <= nc`; `~(nc = 0)`] THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      free_in `m1:num` (concl th) && is_imp(snd(dest_forall(concl th)))
    then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < m1`))
    else failwith "") THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`j + 1 < nc`; `nc <= 4`] THEN ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   (map S2N_KS_RECV_ECC_ITER_TAC (0--2));;

let S2N_KS_RECV_ECC_FINAL_TAC =
  ASM_CASES_TAC `m1 < nc` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `m1 < nc`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `m1 < 4` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m1 < nc`; `nc <= 4`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC (mk_eq(`(cp:num->int64) m1`,s2n_ks_recv_cci)) THENL
     [S2N_KS_RECV_NUM_SPLIT_TAC `m1:num` 4 THENL
       (map S2N_KS_RECV_ECC_STOP_TAC (0--3));
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
        free_in `m1:num` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ENSURES_SEQUENCE_TAC `pc + 0x41340` s2n_ks_recv_M1 THEN CONJ_TAC THENL
       [S2N_KS_RECV_NUM_SPLIT_TAC `m1:num` 4 THENL
         (map S2N_KS_RECV_ECC_MATCH_TAC (0--3));
        S2N_KS_RECV_ECC_PARSE_TAC]];
    SUBGOAL_THEN `m1:num = nc` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m1 <= nc`; `~(m1 < nc)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN
    SUBGOAL_THEN `nc = 1 \/ nc = 2 \/ nc = 3 \/ nc = 4` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`nc <= 4`; `~(nc = 0)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
     (map S2N_KS_RECV_ECC_NOMATCH_TAC (1--4))];;

let S2N_KS_RECV_ECC_TAC =
  S2N_KS_RECV_ECC_SETUP_TAC THEN
  ASM_CASES_TAC `nc = 0` THENL
   [SUBGOAL_THEN `m1 = 0` ASSUME_TAC THENL
     [UNDISCH_TAC `m1 <= nc` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_KS_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC s2n_ks_recv_ex (1--2) THEN S2N_PC_TAC[s2n_ks_recv_zx8nc] THEN
    S2N_FINAL_TAC THEN ASM_REWRITE_TAC[LT_REFL];
    ENSURES_SEQUENCE_TAC `pc + 0x412d4` (s2n_ks_recv_at s2n_ks_recv_EC `0`)
    THEN CONJ_TAC THENL
     [S2N_KS_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC s2n_ks_recv_ex (1--2) THEN
      S2N_PC_TAC[s2n_ks_recv_zx8nc] THEN
      ARM_STEPS_TAC s2n_ks_recv_ex (3--5) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[s2n_ks_recv_zx8nc]) THEN
      S2N_FINAL_TAC;
      MATCH_MP_TAC(BETA_RULE(ISPECL
        [`if m1 < nc then m1 else nc - 1`; s2n_ks_recv_wpEC]
        S2N_KS_RECV_WHILE)) THEN
      CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC; CONJ_TAC] THENL
       [S2N_KS_RECV_ECC_ITERS_TAC; S2N_KS_RECV_ECC_FINAL_TAC]]];;

(* ------------------------------------------------------------------------- *)
(* The hybrid groups for the entry i: the search (from 0x41350) up to the    *)
(* group kept or matched (m2).                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_recv_ksti = parse_term(s2n_ks_recv_kst "i");;

let s2n_ks_recv_P2 =
  mk_abs(`j:num`,
    mk_conj(`(ka:num->bool) j`,
     mk_disj(mk_eq(`(kg:num->int64) j`,mk_comb(`FST:int64#int64#int64->int64`,
                                               s2n_ks_recv_ksti)),
             mk_conj(`~((kslot:num->int64) j = word 0)`,
                     mk_eq(`(kid:num->int16) j`,s2n_ks_recv_gi)))));;

let S2N_KS_RECV_KEM_SETUP_TAC =
  MP_TAC(MP (ISPECL [`word (pc + 1017488):int64`; `nk:num`; `kg:num->int64`;
                     `ka:num->bool`; `kid:num->int16`; `kcv:num->int64`;
                     `kkm:num->int64`; `kfirst:num->byte`; `kcs:num->byte`;
                     `kpk:num->int16`; `kslot:num->int64`;
                     `pv:int64->byte list->bool`;
                     `kv:int64->byte list->bool`;
                     `(ck0:int64,ckm0:int64,ckc0:int64)`;
                     `es:(int16#byte list)list`; `i:num`]
            S2N_KS_RECV_KEM_STEP)
     (ASSUME `i < LENGTH(es:(int16#byte list)list)`)) THEN
  REWRITE_TAC[S2N_KEY_SHARE_KEM_STEP_GCC13_O2_EQ;
              s2n_key_share_kem_accept_gcc13_O2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC (mk_eq(`m2:num`,
    list_mk_comb(`s2n_key_share_first_gcc13_O2`,[`nk:num`; s2n_ks_recv_P2])))
  THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_KS_RECV_FIRST_INDEX o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `m2:num`)) THEN
  BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nk < 256` ASSUME_TAC THENL
   [UNDISCH_TAC `nk <= 4` THEN ARITH_TAC; ALL_TAC];;

let S2N_KS_RECV_BIT01 = prove
 (`(bit 0 (word_zx(word 1:int64):int32) <=> T) /\
   (bit 0 (word_zx(word 0:int64):int32) <=> F)`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let s2n_ks_recv_zx8nk =
  MP (SPEC `nk:num` S2N_KS_RECV_ZX8) (ASSUME `nk < 256`);;

(* The loop over the hybrid groups: at 0x413cc with the index j *)
let s2n_ks_recv_kem_base =
  s2n_ks_recv_common @ s2n_ks_recv_loop_regs @ s2n_ks_recv_iter @
  ["read (memory :> bytes64 (word_add conn (word 648))) s = " ^
   s2n_ks_recv_ccf "(i + 1)"] @
  tl(s2n_ks_recv_kept "i") @ s2n_ks_recv_share @
  ["((!j. j < nc ==> ~((cid:num->int16) j = " ^ s2n_ks_recv_g "i" ^ ")) " ^
   "==> read (memory :> bytes32 (word_add stackpointer (word 2344))) s = " ^
   "word 0)";
   "read (memory :> bytes64 (word_add stackpointer (word 2288))) s = kp";
   "read X28 s = word_zx (" ^ s2n_ks_recv_g "i" ^ ")"];;

let s2n_ks_recv_K =
  s2n_ks_recv_inv "j"
   (s2n_ks_recv_kem_base @
    ["read X0 s = kp"; "read X25 s = word j"; s2n_ks_recv_tables_tm]);;

let s2n_ks_recv_wpK = s2n_ks_recv_wp 0x413cc s2n_ks_recv_K;;

let s2n_ks_recv_kemp_tac = s2n_ks_recv_sim
  S2N_CONNECTION_GET_KEM_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `read X1 s`; `config:int64`; `override:int64`;
   `cpolicy:int64`; `kp:int64`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_ks_recv_pq_tac = s2n_ks_recv_sim
  S2N_PQ_IS_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`pc:num`; `read X30 s`];;

let s2n_ks_recv_kem0_subs =
  [layout "s2n_connection_get_kem_preferences", s2n_ks_recv_kemp_tac;
   layout "s2n_pq_is_enabled", s2n_ks_recv_pq_tac];;

let s2n_ks_recv_kem_thss =
  [[S2N_KS_RECV_CMP16]; [VAL_EQ_0; WORD_SUB_EQ_0; S2N_KS_RECV_BIT01];
   [s2n_ks_recv_zx8nk]; [NOCARRY_WORD_SUB; s2n_ks_recv_zx8nk]];;

(* The facts of the tables at the index jt (a term) of the hybrid groups,  *)
(* and the separation of the fields read from the frame                    *)
let S2N_KS_RECV_INST_KGT_TAC jt lth =
  FIRST_ASSUM(fun th ->
    if s2n_ks_recv_is_tables (concl th) &&
       free_in `s0:armstate` (concl th) then
     let th' = CONJUNCT2(REWRITE_RULE[s2n_ks_recv_tables] th) in
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[WORD_ADD_0]
        (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC jt th') lth))))
    else failwith "S2N_KS_RECV_INST_KGT_TAC") THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && free_in `kg:num->int64` (concl th) &&
       free_in `garr:int64` (concl th) && free_in `kcs:num->byte` (concl th) &&
       not(free_in `read:(armstate,int64)component->armstate->int64`
             (concl th))
    then STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
           (REWRITE_RULE[ALL] (MP (SPEC jt th) lth)))
    else failwith "S2N_KS_RECV_INST_KGT_TAC 2") THEN
  S2N_KS_RECV_SEP_TAC
   [mk_binop `word_add:int64->int64->int64` (mk_comb(`kg:num->int64`,jt))
      `word 8:int64`,2;
    mk_binop `word_add:int64->int64->int64` (mk_comb(`kg:num->int64`,jt))
      `word 16:int64`,16;
    mk_binop `word_add:int64->int64->int64` (mk_comb(`kg:num->int64`,jt))
      `word 32:int64`,1];;

let S2N_KS_RECV_INST_KG_TAC j lth =
  S2N_KS_RECV_INST_KGT_TAC (mk_small_numeral j) lth;;

(* Under ~(kcv j = 0) /\ ~(kkm j = 0): the facts of the KEM and the curve *)
let S2N_KS_RECV_KEMCV_TAC jt =
  let c1 = mk_neg(mk_eq(mk_comb(`kcv:num->int64`,jt),`word 0:int64`))
  and c2 = mk_neg(mk_eq(mk_comb(`kkm:num->int64`,jt),`word 0:int64`)) in
  let hyp = mk_conj(c1,c2) in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = hyp
    then STRIP_ASSUME_TAC(REWRITE_RULE[ALL]
           (MP th (CONJ (ASSUME c1) (ASSUME c2))))
    else failwith "")) THEN
  S2N_KS_RECV_SEP_TAC
   [mk_binop `word_add:int64->int64->int64` (mk_comb(`kkm:num->int64`,jt))
      `word 8:int64`,4;
    mk_binop `word_add:int64->int64->int64` (mk_comb(`kkm:num->int64`,jt))
      `word 14:int64`,2;
    mk_binop `word_add:int64->int64->int64` (mk_comb(`kcv:num->int64`,jt))
      `word 16:int64`,1];;

let s2n_ks_recv_kga_tac jt = s2n_ks_recv_sim
  S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  (map (fun t -> subst [jt,`j:num`] t)
    [`(kg:num->int64) j`; `(kcv:num->int64) j`; `(kkm:num->int64) j`;
     `(knid:num->int32) j`; `pc:num`; `read X30 s`; `read SP s`]);;

let s2n_ks_recv_kem_run jt =
  S2N_KS_RECV_RUNSUB_TAC
   [layout "s2n_kem_group_is_available", s2n_ks_recv_kga_tac jt]
   [0x414d0; 0x413cc; 0x41400] s2n_ks_recv_kem_thss;;

(* An iteration at the numeral index j that does not stop *)
let S2N_KS_RECV_KEM_ITER_TAC j =
  let jt = mk_small_numeral j and j1 = mk_small_numeral (j + 1) in
  let sub t = subst [jt,`j:num`] t in
  let path = ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN s2n_ks_recv_kem_run jt THEN
             S2N_FINAL_TAC in
  S2N_KS_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` jt `nk:num`) ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = mk_binop `(<):num->num->bool`
                   (mk_binop `(+):num->num->num` jt `1`) `nk:num`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_neg(mk_binop `(<=):num->num->bool` `nk:num` j1))
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = mk_binop `(<):num->num->bool`
                   (mk_binop `(+):num->num->num` jt `1`) `nk:num`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_INST_KG_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nk:num`)) THEN
  ASM_CASES_TAC (sub `(kcv:num->int64) j = word 0`) THENL
   [path;
    ASM_CASES_TAC (sub `(kkm:num->int64) j = word 0`) THENL
     [path;
      S2N_KS_RECV_KEMCV_TAC jt THEN
      ASM_CASES_TAC (sub `(knid:num->int32) j = word 0`) THENL
       [path;
        SUBGOAL_THEN (sub `(ka:num->bool) j`) ASSUME_TAC THENL
         [EXPAND_TAC "ka" THEN BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(fun th -> if is_neg(concl th) &&
            is_conj(dest_neg(concl th)) &&
            lhand(dest_neg(concl th)) = sub `(ka:num->bool) j`
          then MAP_EVERY ASSUME_TAC
                (CONJUNCTS(REWRITE_RULE[DE_MORGAN_THM;
                   ASSUME(sub `(ka:num->bool) j`)] th))
          else failwith "") THEN
        ASM_CASES_TAC (sub `(kslot:num->int64) j = word 0`) THENL
         [path;
          FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN path]]]];;

let s2n_ks_recv_M2 =
  s2n_ks_recv_q
   (s2n_ks_recv_kem_base @
    ["read X27 s = (kg:num->int64) m2";
     "read X3 s = word_add conn (word 768)";
     "read X25 s = word m2"; s2n_ks_recv_tables_tm]);;

(* ka j: the four facts of the availability *)
let S2N_KS_RECV_KA_TAC jt =
  FIRST_ASSUM(fun th -> if concl th = mk_comb(`ka:num->bool`,jt) then
    MP_TAC th else failwith "S2N_KS_RECV_KA_TAC") THEN
  EXPAND_TAC "ka" THEN BETA_TAC THEN STRIP_TAC;;

let s2n_ks_recv_fstkst =
  mk_comb(`FST:int64#int64#int64->int64`,s2n_ks_recv_ksti);;

(* The search stops at the group kept, at the numeral index j *)
let S2N_KS_RECV_KEM_STOP_TAC j =
  let jt = mk_small_numeral j in
  S2N_KS_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = mk_eq(mk_comb(`kg:num->int64`,jt),s2n_ks_recv_fstkst))) THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_INST_KG_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nk:num`)) THEN
  S2N_KS_RECV_KA_TAC jt THEN S2N_KS_RECV_KEMCV_TAC jt THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN s2n_ks_recv_kem_run jt THEN
  S2N_FINAL_TAC;;

(* The search finds the group with the code at the numeral index j *)
let S2N_KS_RECV_KEM_MATCH_TAC j =
  let jt = mk_small_numeral j in
  S2N_KS_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_INST_KG_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nk:num`)) THEN
  S2N_KS_RECV_KA_TAC jt THEN S2N_KS_RECV_KEMCV_TAC jt THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN s2n_ks_recv_kem_run jt THEN
  S2N_FINAL_TAC;;

(* No group: the last iteration, at nk - 1 = j *)
let S2N_KS_RECV_KEM_NOMATCH_TAC n =
  let j = n - 1 in
  let jt = mk_small_numeral j and nt = mk_small_numeral n in
  let sub t = subst [jt,`j:num`] t in
  let path = ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN s2n_ks_recv_kem_run jt THEN
             S2N_FINAL_TAC in
  S2N_KS_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` jt nt) ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      free_in `kslot:num->int64` (concl th) &&
      free_in `ka:num->bool` (concl th) &&
      not(free_in `read:(armstate,int64)component->armstate->int64`
            (concl th)) &&
      not(free_in `m2:num` (concl th))
    then ASSUME_TAC(BETA_RULE(MP (SPEC jt th)
           (ASSUME(mk_binop `(<):num->num->bool` jt nt))))
    else failwith "KEM NOMATCH") THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_INST_KG_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt nt)) THEN
  ASM_CASES_TAC (sub `(kcv:num->int64) j = word 0`) THENL
   [path;
    ASM_CASES_TAC (sub `(kkm:num->int64) j = word 0`) THENL
     [path;
      S2N_KS_RECV_KEMCV_TAC jt THEN
      ASM_CASES_TAC (sub `(knid:num->int32) j = word 0`) THENL
       [path;
        SUBGOAL_THEN (sub `(ka:num->bool) j`) ASSUME_TAC THENL
         [EXPAND_TAC "ka" THEN BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(fun th -> if is_neg(concl th) &&
            is_conj(dest_neg(concl th)) &&
            lhand(dest_neg(concl th)) = sub `(ka:num->bool) j`
          then MAP_EVERY ASSUME_TAC
                (CONJUNCTS(REWRITE_RULE[DE_MORGAN_THM;
                   ASSUME(sub `(ka:num->bool) j`)] th))
          else failwith "") THEN
        ASM_CASES_TAC (sub `(kslot:num->int64) j = word 0`) THENL
         [path;
          FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN path]]]];;

let S2N_KS_RECV_KEM_FINAL_TAC parse_tac =
  ASM_CASES_TAC `m2 < nk` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `m2 < nk`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `m2 < 4` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m2 < nk`; `nk <= 4`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC (mk_eq(`(kg:num->int64) m2`,s2n_ks_recv_fstkst)) THENL
     [S2N_KS_RECV_NUM_SPLIT_TAC `m2:num` 4 THENL
       (map S2N_KS_RECV_KEM_STOP_TAC (0--3));
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
        free_in `m2:num` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ENSURES_SEQUENCE_TAC `pc + 0x41400` s2n_ks_recv_M2 THEN CONJ_TAC THENL
       [S2N_KS_RECV_NUM_SPLIT_TAC `m2:num` 4 THENL
         (map S2N_KS_RECV_KEM_MATCH_TAC (0--3));
        parse_tac]];
    SUBGOAL_THEN `m2:num = nk` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m2 <= nk`; `~(m2 < nk)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN
    SUBGOAL_THEN `nk = 1 \/ nk = 2 \/ nk = 3 \/ nk = 4` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`nk <= 4`; `~(nk = 0)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
     (map S2N_KS_RECV_KEM_NOMATCH_TAC (1--4))];;

let S2N_KS_RECV_JOIN_INJ = prove
 (`!(x:int64) (y:int64) h l.
     (word_join x y:int128) = word_join h l ==> x = h /\ y = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_128; DIMINDEX_64; ARITH] THEN
  MP_TAC(ISPEC `y:int64` VAL_BOUND) THEN MP_TAC(ISPEC `l:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(AP_TERM `\v. v MOD 18446744073709551616` th) THEN
    MP_TAC(AP_TERM `\v. v DIV 18446744073709551616` th)) THEN
  BETA_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[MOD_LT; DIV_LT; ADD_CLAUSES]);;

let S2N_KS_RECV_BYTES128_64 = prove
 (`!(a:int64) s h l.
     read (memory :> bytes128 a) s = word_join (h:int64) (l:int64)
     ==> read (memory :> bytes64 a) s = l /\
         read (memory :> bytes64 (word_add a (word 8))) s = h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_KS_RECV_JOIN_INJ) THEN
  MESON_TAC[]);;

let S2N_KS_RECV_CMP_SUM16 = prove
 (`!n (a:byte) (b:int16).
     n < 65536 /\ val a + val b < 65536
     ==> (val(word_sub
               (word_zx(word_zx(word_zx(word n:int16):int32):int64):int32)
               (word_zx(word_zx(word_zx(word_zx(word_add
                  (word_zx(word_zx(word_zx a:int32):int64):int32)
                  (word_zx(word_zx(word_zx b:int32):int64):int32)):int64)
                  :int32):int16):int32)) = 0 <=>
          n = val a + val b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD; DIMINDEX_8;
              DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `a:byte` VAL_BOUND) THEN MP_TAC(ISPEC `b:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `n < 2 EXP 16 /\ n < 2 EXP 32 /\ n < 2 EXP 64 /\
    val(a:byte) < 2 EXP 32 /\ val a < 2 EXP 64 /\
    val(b:int16) < 2 EXP 32 /\ val b < 2 EXP 64 /\
    val a + val b < 2 EXP 16 /\ val a + val b < 2 EXP 32 /\
    val a + val b < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`n < 65536`; `val(a:byte) + val(b:int16) < 65536`;
      `val(a:byte) < 2 EXP 8`; `val(b:int16) < 2 EXP 16`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]]);;

let S2N_KS_RECV_SP_TOP = prove
 (`!sp:int64 k n. 2464 <= val(word_add sp (word 2464)) /\ k + n <= 2464
                  ==> val(word_add sp (word k)) + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ 2464 MOD 2 EXP 64 = 2464`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `k + n <= 2464` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + 2464 < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + k) MOD 2 EXP 64 = val sp + k`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MAP_EVERY UNDISCH_TAC
       [`val(sp:int64) + 2464 < 2 EXP 64`; `k + n <= 2464`]
      THEN ARITH_TAC;
      MAP_EVERY UNDISCH_TAC
       [`val(sp:int64) + 2464 < 2 EXP 64`; `k + n <= 2464`]
      THEN ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `2464 <= (val(sp:int64) + 2464) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + 2464) MOD 2 EXP 64 = (val sp + 2464) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    MAP_EVERY UNDISCH_TAC [`~(val(sp:int64) + 2464 < 2 EXP 64)`;
                           `val(sp:int64) < 2 EXP 64`] THEN ARITH_TAC;
    MAP_EVERY UNDISCH_TAC [`val(sp:int64) < 2 EXP 64`] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The shares of a hybrid group (from 0x41400, the group m2 matched).        *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_recv_kmi = `(kkm:num->int64) m2`
and s2n_ks_recv_kcvi = `(kcv:num->int64) m2`;;

let s2n_ks_recv_cs = `val((kcs:num->byte) m2)`
and s2n_ks_recv_pk = `val((kpk:num->int16) m2)`;;

let s2n_ks_recv_krecv_tac rct off = s2n_ks_recv_sim
  (REWRITE_RULE[s2n_client_key_share_kem_recv_contract_gcc13_O2]
    (ASSUME `s2n_client_key_share_kem_recv_contract_gcc13_O2 pc 2048 tga
              tlsb ea el ev lr ll kv`))
  [`word_add stackpointer (word 2320):int64`;
   `word_add stackpointer (word 2368):int64`; s2n_ks_recv_kmi;
   `word_add bdata (word(val(cur:int32) + 4)):int64`; rct;
   `word(LENGTH(SND(EL i (es:(int16#byte list)list)))):int32`;
   `(kpk:num->int16) m2`;
   list_mk_comb(`SUB_LIST:num#num->byte list->byte list`,
     [mk_pair(off,s2n_ks_recv_pk); s2n_ks_recv_ki]);
   `read X30 s`; `read SP s`];;

let s2n_ks_recv_hyb_tac rct off = s2n_ks_recv_sim
 S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`word_add stackpointer (word 2320):int64`;
   `word_add stackpointer (word 2360):int64`; `(kg:num->int64) m2`;
   s2n_ks_recv_kcvi; `word_add bdata (word(val(cur:int32) + 4)):int64`; rct;
   `word(LENGTH(SND(EL i (es:(int16#byte list)list)))):int32`;
   `(kcs:num->byte) m2`;
   list_mk_comb(`SUB_LIST:num#num->byte list->byte list`,
     [mk_pair(off,s2n_ks_recv_cs); s2n_ks_recv_ki]);
   `pv:int64->byte list->bool`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `lr:int64`;
   `ll:num`];;

let s2n_ks_recv_kfree_tac = s2n_ks_recv_sim
  (REWRITE_RULE[s2n_client_key_share_kem_free_contract_gcc13_O2]
    (ASSUME `s2n_client_key_share_kem_free_contract_gcc13_O2 pc 2048 tga
              tlsb ea el ev lr ll`))
  [`read X0 s`; `read X30 s`; `read SP s`];;

let s2n_ks_recv_kparse_subs krecv hyb =
  [layout "s2n_kem_recv_public_key", krecv;
   layout "s2n_client_key_share_recv_hybrid_partial_ecc", hyb;
   layout "s2n_kem_group_free", s2n_ks_recv_kfree_tac];;

let s2n_ks_recv_kparse_thss =
  [[MP (SPECL [`LENGTH(SND(EL i (es:(int16#byte list)list)))`;
               `(kcs:num->byte) m2`; `(kpk:num->int16) m2`]
          S2N_KS_RECV_CMP_SUM16)
       (CONJ (ASSUME `LENGTH(SND(EL i (es:(int16#byte list)list))) < 65536`)
             (ASSUME `val((kcs:num->byte) m2) + val((kpk:num->int16) m2) <
                      65536`))];
   [S2N_KS_RECV_CMP16]; [VAL_EQ_0; WORD_SUB_EQ_0; S2N_KS_RECV_BIT01];
   [s2n_ks_recv_zx8nk];
   [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH_RULE `0 < 32`;
    ARITH_RULE `0 < 64`]];;

(* The facts at s0 of a path from 0x41400 *)
let S2N_KS_RECV_KPATH_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_KS_RECV_ENTRY_FACTS_TAC "s0" `i:num` `cur:int32` THEN
  S2N_KS_RECV_INST_KGT_TAC `m2:num` (ASSUME `m2 < nk`) THEN
  S2N_KS_RECV_KA_TAC `m2:num` THEN S2N_KS_RECV_KEMCV_TAC `m2:num` THEN
  SUBGOAL_THEN `val((kcs:num->byte) m2) + val((kpk:num->int16) m2) < 65536`
  ASSUME_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC ORELSE
    (FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `val((kcs:num->byte) m2) + val((kpk:num->int16) m2) < 2 EXP 16`)) THEN
     CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) && is_forall(lhand(concl th)) &&
      free_in `cid:num->int16` (lhand(concl th))
    then ASSUME_TAC(MP th (ASSUME(lhand(concl th)))) else failwith "") THEN
  ASSUME_TAC WORD_ADD_0;;

let S2N_KS_RECV_KPARSE_PRE_TAC =
  SUBGOAL_THEN (mk_forall(`j:num`,mk_imp(`j < nc`,
      mk_neg(mk_eq(`(cid:num->int16) j`,s2n_ks_recv_gi))))) ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if concl th =
        mk_eq(`(kid:num->int16) m2`,s2n_ks_recv_gi)
      then SUBST1_TAC(SYM th) else failwith "") THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        free_in `kid:num->int16` (concl th) &&
        free_in `cid:num->int16` (concl th) then MATCH_MP_TAC th
      else failwith "") THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_KS_RECV_DATA_NZ_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_key_share_kem_accept_gcc13_O2]) THEN
  S2N_KS_RECV_KEEP_TAC;;

let S2N_KS_RECV_KMISMATCH_TAC =
  S2N_KS_RECV_KPATH_INIT_TAC THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN
  S2N_KS_RECV_RUNSUB_TAC [] [0x414d0] s2n_ks_recv_kparse_thss THEN
  S2N_FINAL_TAC;;

(* The bytes of a part of the share: SUB_LIST(off,len) k at data + off *)
let S2N_KS_RECV_SUBK_TAC off len =
  let lenk = mk_comb(`LENGTH:byte list->num`,s2n_ks_recv_ki) in
  let addr = `word_add bdata (word(val(cur:int32) + 4)):int64` in
  let eqn = mk_eq(lenk,mk_binop `(+):num->num->num` s2n_ks_recv_cs
                     s2n_ks_recv_pk) in
  W(fun (_,w) -> let st = rand w in
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && rand c = s2n_ks_recv_ki && free_in st c then
      MP_TAC(SPECL [addr; lenk; s2n_ks_recv_ki; off; len; st]
               S2N_KS_RECV_BYTELIST_SUB) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ACCEPT_TAC th;
          (UNDISCH_TAC eqn ORELSE UNDISCH_TAC(mk_eq(rhs eqn,lhs eqn))) THEN
          ARITH_TAC];
        REWRITE_TAC[WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                    ADD_CLAUSES] THEN
        DISCH_TAC]
    else failwith "S2N_KS_RECV_SUBK_TAC"));;

let S2N_KS_RECV_BYTES128_64_0 = prove
 (`!(a:int64) s.
     read (memory :> bytes128 a) s = word 0
     ==> read (memory :> bytes64 a) s = word 0 /\
         read (memory :> bytes64 (word_add a (word 8))) s = word 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_KS_RECV_BYTES128_64 THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[word_join; VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES]);;

let s2n_ks_recv_addr_conv =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

(* bytes128 at a as the join of the two bytes64 facts at the current state *)
let S2N_KS_RECV_B128_TAC a =
  W(fun (asl,w) ->
    let s = rand w in
    let th = ISPECL [`memory:(armstate,int64->byte)component`; a; s]
               (el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)) in
    MP_TAC(CONV_RULE s2n_ks_recv_addr_conv th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

(* The two bytes64 halves of a bytes128 fact at a, at the current state *)
let S2N_KS_RECV_B64_TAC a =
  W(fun (asl,w) ->
    let s = rand w in
    let l = vsubst [s,`s:armstate`]
              (subst [a,`aa:int64`] `read (memory :> bytes128 aa) s`) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                      asl) in
    let th2 = if rhs(concl th) = `word 0:int128`
              then MATCH_MP S2N_KS_RECV_BYTES128_64_0 th
              else MATCH_MP S2N_KS_RECV_BYTES128_64 th in
    STRIP_ASSUME_TAC(CONV_RULE s2n_ks_recv_addr_conv th2));;

let s2n_ks_recv_lenk = mk_comb(`LENGTH:byte list->num`,s2n_ks_recv_ki);;

let s2n_ks_recv_sub_tm off len =
  list_mk_comb(`SUB_LIST:num#num->byte list->byte list`,
               [mk_pair(off,len); s2n_ks_recv_ki]);;

(* The facts for the callees of a path: the parts of the share read, the  *)
(* values of the cursors, and the bounds                                  *)
let S2N_KS_RECV_KFACTS_TAC parts =
  MAP_EVERY (fun (off,len) -> S2N_KS_RECV_SUBK_TAC off len) parts THEN
  MAP_EVERY (fun v ->
    SUBGOAL_THEN
     (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,v)),v))
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `(kcs:num->byte) m2` VAL_BOUND) THEN
      MP_TAC(ISPEC `(kpk:num->int16) m2` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_8; DIMINDEX_16] THEN ARITH_TAC;
      ALL_TAC]) [s2n_ks_recv_cs; s2n_ks_recv_pk] THEN
  MAP_EVERY (fun t ->
    SUBGOAL_THEN t ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        mk_eq(mk_binop `(+):num->num->num` s2n_ks_recv_cs s2n_ks_recv_pk,
              s2n_ks_recv_lenk))) THEN ARITH_TAC;
      ALL_TAC])
   [mk_binop `(<=):num->num->bool`
      (mk_binop `(+):num->num->num` `0` s2n_ks_recv_pk) s2n_ks_recv_lenk;
    mk_binop `(<=):num->num->bool`
      (mk_binop `(+):num->num->num` `0` s2n_ks_recv_cs) s2n_ks_recv_lenk;
    mk_binop `(<=):num->num->bool`
      (mk_binop `(+):num->num->num` s2n_ks_recv_pk s2n_ks_recv_cs)
      s2n_ks_recv_lenk;
    mk_binop `(<=):num->num->bool`
      (mk_binop `(+):num->num->num` s2n_ks_recv_cs s2n_ks_recv_pk)
      s2n_ks_recv_lenk] THEN
  ASSUME_TAC(SPEC s2n_ks_recv_lenk LE_REFL) THEN
  SUBGOAL_THEN `~(word_add conn (word 768):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KS_RECV_ADD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `2360`; `104`] S2N_KS_RECV_SP_TOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC];;

let s2n_ks_recv_pcoff g =
  let (asl,w) = g in
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = pct) asl))) in
  match v with
    Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
      when is_numeral n -> dest_small_numeral n
  | _ -> -1;;

let s2n_ks_recv_kvt off =
  list_mk_comb(`kv:int64->byte list->bool`,
    [s2n_ks_recv_kmi; s2n_ks_recv_sub_tm off s2n_ks_recv_pk]);;

let s2n_ks_recv_pvt off =
  list_mk_comb(`pv:int64->byte list->bool`,
    [s2n_ks_recv_kcvi; s2n_ks_recv_sub_tm off s2n_ks_recv_cs]);;

(* The separation of the parts of the share from the frame *)
let S2N_KS_RECV_KSEP_TAC parts =
  let base = `val(cur:int32) + 4` in
  MAP_EVERY (fun (off,len) ->
    let x = if off = `0` then base
            else mk_binop `(+):num->num->num` base off in
    let addr = mk_binop `word_add:int64->int64->int64` `bdata:int64`
                 (mk_comb(`word:num->int64`,x)) in
    MAP_EVERY (fun b ->
      let tm = list_mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                            [mk_pair(addr,len); b]) in
      SUBGOAL_THEN tm ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_KS_RECV_NONOVERLAPPING_SUB THEN
        EXISTS_TAC `val(bsize:int32)` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC ORELSE
          (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
          MAP_EVERY UNDISCH_TAC
           [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
               (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
             LENGTH(SND(EL i es)) <= val(wc:int32)`;
            `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
               (SUB_LIST(0,i) (es:(int16#byte list)list))) = val(cur:int32)`;
            `val(wc:int32) <= val(bsize:int32)`;
            mk_eq(mk_binop `(+):num->num->num` s2n_ks_recv_cs s2n_ks_recv_pk,
                  s2n_ks_recv_lenk)] THEN
          ARITH_TAC];
        ALL_TAC])
     [`conn:int64,4280`; `stackpointer:int64,2464`; `tlsb:int64,36`;
      `lr:int64,ll:num`]) parts;;

let S2N_KS_RECV_KPATH_TAC (krecv_rc,krecv_off) (hyb_rc,hyb_off) parts =
  let addc = RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) in
  let subs = s2n_ks_recv_kparse_subs
    (fun k -> s2n_ks_recv_krecv_tac krecv_rc krecv_off k THEN addc)
    (fun k -> s2n_ks_recv_hyb_tac hyb_rc hyb_off k THEN addc) in
  let run stops = S2N_KS_RECV_RUNSUB_TAC subs stops s2n_ks_recv_kparse_thss in
  S2N_KS_RECV_KPATH_INIT_TAC THEN
  ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN run [0x414d0; 0x41440] THEN
  S2N_KS_RECV_B64_TAC `word_add stackpointer (word 2440):int64` THEN
  S2N_KS_RECV_KFACTS_TAC parts THEN S2N_KS_RECV_KSEP_TAC parts THEN
  run [0x414d0; 0x41490] THEN
  W(fun g -> if s2n_ks_recv_pcoff g = 0x41490 then
     S2N_KS_RECV_B128_TAC `word_add stackpointer (word 2360):int64` THEN
     S2N_KS_RECV_B128_TAC `word_add stackpointer (word 2440):int64` THEN
     run [0x414d0; 0x414c4] THEN
     S2N_KS_RECV_B64_TAC `word_add conn (word 768):int64` THEN
     S2N_KS_RECV_B64_TAC `word_add conn (word 848):int64` THEN
     run [0x414d0]
   else ALL_TAC) THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[s2n_key_share_kem_accept_gcc13_O2] THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The back edge of the main loop (more entries follow the entry i).         *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_BACK_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`;
                `i:num`] S2N_KS_RECV_ENTRY_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `~(wc = word(val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
              (SUB_LIST(0,i) (es:(int16#byte list)list)))):int32)`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN
     `(val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list)))) MOD 2 EXP 32 =
      val rc + 2 + LENGTH(tls_list tls_key_share_entry (SUB_LIST(0,i) es))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MAP_EVERY UNDISCH_TAC
       [`2 + LENGTH(tls_list tls_key_share_entry
           (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
         LENGTH(SND(EL i es)) <= LENGTH(l:byte list)`;
        `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
        `val(rc:int32) <= val(wc:int32)`; `val(wc:int32) < 2 EXP 32`] THEN
      ARITH_TAC;
      MAP_EVERY UNDISCH_TAC
       [`2 + LENGTH(tls_list tls_key_share_entry
           (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
         LENGTH(SND(EL i es)) <= LENGTH(l:byte list)`;
        `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
        `val(rc:int32) <= val(wc:int32)`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  S2N_KS_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (1--3) THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
  S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The exit of the main loop: after the last well-formed entry, either the   *)
(* end of the vector (the HelloRetryRequest checks) or a malformed rest t.   *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_recv_cck =
  `s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc0
    (es:(int16#byte list)list)`;;

let s2n_ks_recv_fstkstk =
  `FST(s2n_key_share_kem_gcc13_O2 (word (pc + 1017488)) nk kg ka kid kcv kkm
        kfirst kcs kpk kslot pv kv (ck0,ckm0,ckc0)
        (es:(int16#byte list)list))`;;

let S2N_KS_RECV_EXIT_FACTS_TAC =
  SUBGOAL_THEN
   `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) - 2 = LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list)`;
      `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) + 2 <= val(wc:int32)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  REWRITE_TAC[SUB_LIST_LENGTH];;

(* The splits of the HelloRetryRequest checks (k = LENGTH es is 1 or not) *)
let S2N_KS_RECV_HRR_REST_TAC ck cc (path:tactic) =
  let valtac x =
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0] o
      check (fun th -> concl th = mk_neg(mk_eq(x,`word 0:int64`)))) in
  ASM_CASES_TAC (mk_eq(ck,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC (mk_eq(cc,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
     [ASM_CASES_TAC `val(actual:byte) <= 33` THEN ASM_REWRITE_TAC[] THENL
       [path;
        ASM_CASES_TAC `sm:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
         [path; path]];
      valtac cc THEN path];
    valtac ck THEN path];;

let s2n_ks_recv_hrr_cond =
  `33 < val (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv) /\
   bit 4 (htype:int32)`;;

let S2N_KS_RECV_EXIT_PATH_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (1--3) THEN
  TRY(S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; WORD_SUB_REFL;
                 VAL_WORD_0]) THEN
  S2N_RUN_TAC (s2n_ks_recv_ex, s2n_ks_recv_hrr_subs) THEN S2N_FINAL_TAC;;

let S2N_KS_RECV_EXIT_END_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `t:byte list = []`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH; ADD_CLAUSES]) THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ; WORD_VAL] THEN
  REWRITE_TAC[S2N_KS_RECV_UNWIND2] THEN
  SUBGOAL_THEN
   `word(val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (es:(int16#byte list)list))):int32 = wc`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) &&
        rhs(concl th) = `val(wc:int32)` &&
        free_in `tls_list:(int16#byte list->byte list)->
                          (int16#byte list)list->byte list` (concl th)
      then REWRITE_TAC[th; WORD_VAL] else failwith "");
    ALL_TAC] THEN
  SUBGOAL_THEN `word_zx(word(LENGTH(es:(int16#byte list)list)):int64):int32 =
                word(LENGTH es)`
  ASSUME_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_64] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `LENGTH(es:(int16#byte list)list) < 16384` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(es:(int16#byte list)list) = 1` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC s2n_ks_recv_hrr_cond THEN
    S2N_KS_RECV_HRR_REST_TAC s2n_ks_recv_fstkstk s2n_ks_recv_cck
      S2N_KS_RECV_EXIT_PATH_TAC;
    SUBGOAL_THEN
     `~(val(word_sub (word(LENGTH(es:(int16#byte list)list))) (word 1):int32) =
        0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ; VAL_WORD;
                  DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `LENGTH(es:(int16#byte list)list) MOD 4294967296 =
                    LENGTH es` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN
        UNDISCH_TAC `LENGTH(es:(int16#byte list)list) < 16384` THEN
        ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC s2n_ks_recv_hrr_cond THEN ASM_REWRITE_TAC[] THENL
     [S2N_KS_RECV_EXIT_PATH_TAC;
      S2N_KS_RECV_HRR_REST_TAC s2n_ks_recv_fstkstk s2n_ks_recv_cck
        S2N_KS_RECV_EXIT_PATH_TAC]];;

(* The malformed rest t: the read of its group or length fails, or the     *)
(* key_exchange is longer than the bytes left                              *)
let s2n_ks_recv_curk =
  `word(val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list))):int32`;;

let S2N_KS_RECV_EXIT_REST_TAC =
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  SUBGOAL_THEN
   `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (es:(int16#byte list)list)) < 2 EXP 32 /\ 0 < LENGTH(t:byte list)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(t:byte list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
      `val(wc:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC (mk_eq(`curk:int32`,s2n_ks_recv_curk)) THEN
  SUBGOAL_THEN
   `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (es:(int16#byte list)list)) = val(curk:int32)`
  ASSUME_TAC THENL
   [EXPAND_TAC "curk" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(curk:int32) <= val(wc:int32)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) = val(curk:int32)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(wc:int32 = curk)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) = val(curk:int32)`;
      `0 < LENGTH(t:byte list)`] THEN ARITH_TAC;
    ALL_TAC];;

(* The bytes of t at the cursor curk, at s0 *)
let S2N_KS_RECV_EXIT_REST_MEM_TAC bounds =
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `l:byte list` &&
                           free_in `s0:armstate` (concl th)
    then MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`; `l:byte list`;
                       `es:(int16#byte list)list`; `t:byte list`;
                       `s0:armstate`] S2N_KS_RECV_REST_MEM)
    else failwith "S2N_KS_RECV_EXIT_REST_MEM_TAC") THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (es:(int16#byte list)list)) + 2 = val(curk:int32) + 2`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (es:(int16#byte list)list)) = val(curk:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th =
     `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
       (es:(int16#byte list)list)) = val(curk:int32)`
    then REWRITE_TAC[th] else failwith "") THEN
  DISCH_THEN(fun th ->
    let _,rest = CONJ_PAIR th in
    let i2,i4 = CONJ_PAIR rest in
    MAP_EVERY (fun b ->
      let ith = if b = 2 then i2 else i4 in
      ASSUME_TAC(MP ith (ASSUME(lhand(concl ith))))) bounds);;

let s2n_ks_recv_back3_tac =
  ARM_STEPS_TAC s2n_ks_recv_ex (1--3) THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (4--6);;

let S2N_KS_RECV_EXIT_REST_PATHS_TAC =
  ASM_CASES_TAC `LENGTH(t:byte list) < 2` THENL
   [SUBGOAL_THEN
     `LENGTH(t:byte list) < 4 /\ val(wc:int32) < val(curk:int32) + 2`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
           (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
        `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
           (es:(int16#byte list)list)) = val(curk:int32)`;
        `LENGTH(t:byte list) < 2`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    s2n_ks_recv_back3_tac THEN
    s2n_ks_recv_rd_any s2n_ks_recv_u1 `curk:int32` 7 THEN
    S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add curk (word 2):int32) = val curk + 2 /\
                ~(val(wc:int32) < val(curk:int32) + 2) /\
                val(curk:int32) + 2 <= val(wc:int32)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_KS_RECV_VAL_ADD_LE THEN EXISTS_TAC `wc:int32`;
      ALL_TAC; ALL_TAC]
    THEN
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) = val(curk:int32)`;
      `~(LENGTH(t:byte list) < 2)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(t:byte list) < 4` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(wc:int32) < (val(curk:int32) + 2) + 2 /\
                  2 <= LENGTH(t:byte list)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
           (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
        `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
           (es:(int16#byte list)list)) = val(curk:int32)`;
        `LENGTH(t:byte list) < 4`; `~(LENGTH(t:byte list) < 2)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_KS_RECV_EXIT_REST_MEM_TAC [2] THEN
    s2n_ks_recv_back3_tac THEN
    s2n_ks_recv_rd s2n_ks_recv_u1 `curk:int32`
      `word_bytereverse(word(tls_num(SUB_LIST(0,2) t))):int16` 7 THEN
    ARM_STEPS_TAC s2n_ks_recv_ex (8--11) THEN
    s2n_ks_recv_rd_any s2n_ks_recv_u2 `word_add curk (word 2):int32` 12 THEN
    S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* 4 <= LENGTH t: the key_exchange is longer than the bytes left *)
  SUBGOAL_THEN `LENGTH(t:byte list) < 4 + tls_num(SUB_LIST(2,2) t)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      free_in `s2n_get_key_share_gcc13_O2` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_KS_RECV_ENTRY] THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    POP_ASSUM MP_TAC THEN UNDISCH_TAC `~(LENGTH(t:byte list) < 4)` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < (val(curk:int32) + 2) + 2) /\
                2 <= LENGTH(t:byte list) /\ 4 <= LENGTH(t:byte list) /\
                val(word_add curk (word 4):int32) = val curk + 4 /\
                tls_num(SUB_LIST(2,2) (t:byte list)) < 65536`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALL_TAC; ALL_TAC; ALL_TAC;
      MATCH_MP_TAC S2N_KS_RECV_VAL_ADD_LE THEN EXISTS_TAC `wc:int32`;
      MP_TAC(ISPEC `SUB_LIST(2,2) (t:byte list)` TLS_NUM_BOUND) THEN
      REWRITE_TAC[LENGTH_SUB_LIST] THEN
      UNDISCH_TAC `~(LENGTH(t:byte list) < 4)` THEN
      SIMP_TAC[ARITH_RULE `~(l < 4) ==> MIN 2 (l - 2) = 2`] THEN
      CONV_TAC NUM_REDUCE_CONV] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) = val(curk:int32)`;
      `~(LENGTH(t:byte list) < 4)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tls_num(SUB_LIST(2,2) (t:byte list)) <=
                  val(word_sub wc (word_add curk (word 4)):int32))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`wc:int32`; `word_add curk (word 4):int32`]
      S2N_KS_RECV_VAL_SUB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
           (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
        `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
           (es:(int16#byte list)list)) = val(curk:int32)`;
        `~(LENGTH(t:byte list) < 4)`] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list) = val(wc:int32)`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) = val(curk:int32)`;
      `LENGTH(t:byte list) < 4 + tls_num(SUB_LIST(2,2) t)`;
      `~(LENGTH(t:byte list) < 4)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_KS_RECV_EXIT_REST_MEM_TAC [2;4] THEN
  s2n_ks_recv_back3_tac THEN
  s2n_ks_recv_rd s2n_ks_recv_u1 `curk:int32`
    `word_bytereverse(word(tls_num(SUB_LIST(0,2) t))):int16` 7 THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (8--11) THEN
  s2n_ks_recv_rd s2n_ks_recv_u2 `word_add curk (word 2):int32`
    `word_bytereverse(word(tls_num(SUB_LIST(2,2) t))):int16` 12 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (13--18) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; NOCARRY_WORD_SUB;
    MP (SPEC `tls_num(SUB_LIST(2,2) (t:byte list))` S2N_KS_RECV_ZX16)
       (ASSUME `tls_num(SUB_LIST(2,2) (t:byte list)) < 65536`)] THEN
  S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The cases before the entries: NULL pointers, fewer than 2 bytes, a length *)
(* of the vector other than the bytes left.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `ep:int64`; `kp:int64`; `nc:num`;
    `carr:int64`; `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
    `cslot:num->int64`; `nk:num`; `garr:int64`; `kg:num->int64`;
    `kid:num->int16`; `kcv:num->int64`; `kkm:num->int64`; `knid:num->int32`;
    `kfirst:num->byte`; `kcs:num->byte`; `kpk:num->int16`;
    `kslot:num->int64`; `cc0:int64`; `ck0:int64`; `ckm0:int64`;
    `ckc0:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
    `htype:int32`; `sm:int32`; `eds:int32`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `l:byte list`; `pv:int64->byte list->bool`;
    `kv:int64->byte list->bool`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 2464 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `lr:int64`; `ll:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let c1,rest = CONJ_PAIR rest in
    let c2,rest = CONJ_PAIR rest in
    let c3,rest = CONJ_PAIR rest in
    let c4,rest = CONJ_PAIR rest in
    let c5,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN ASSUME_TAC mmc THEN
    ASSUME_TAC c1 THEN ASSUME_TAC c2 THEN ASSUME_TAC c3 THEN
    ASSUME_TAC c4 THEN ASSUME_TAC c5 THEN MP_TAC rest);;

let S2N_KS_RECV_NULL_CONN_TAC =
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC;;

let S2N_KS_RECV_NULL_EXT_TAC =
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC;;

let S2N_KS_RECV_START_TAC =
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(extension:int64) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64` ASSUME_TAC
  THENL
   [UNDISCH_TAC `val(bdata:int64) + val(bsize:int32) < 2 EXP 64` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `2282`] S2N_KS_RECV_SP_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  S2N_KS_RECV_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_KS_RECV_BYTELIST_LENGTH));;

let S2N_KS_RECV_SHORT_TAC =
  SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 2` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `LENGTH(l:byte list) < 2`] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_KS_RECV_PRESERVED_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RUN_TAC (s2n_ks_recv_ex,
    [s2n_ks_recv_csub;
     layout "s2n_stuffer_read_uint16", s2n_ks_recv_ru16_0]) THEN
  S2N_FINAL_TAC;;

let S2N_KS_RECV_LEN_TAC =
  ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
  SUBGOAL_THEN `n < 65536` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC S2N_KS_RECV_LENGTH_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 2) /\ val rc + 2 <= val wc`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `~(LENGTH(l:byte list) < 2)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`rc:int32`; `wc:int32`; `n:num`] S2N_KS_RECV_LENGTH_TEST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_CASES_TAC `n = LENGTH(l:byte list) - 2` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `val(wc:int32) - val(rc:int32) - 2 = n` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
        `LENGTH(l:byte list) - 2 = n`] THEN ARITH_TAC;
      ALL_TAC];
    SUBGOAL_THEN `~(val(wc:int32) - val(rc:int32) - 2 = n)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
        `~(n = LENGTH(l:byte list) - 2)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_KS_RECV_PRESERVED_TAC THEN S2N_KS_RECV_HEAD_TAC THEN
    S2N_PC_TAC[] THEN
    S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC];;

let S2N_KS_RECV_DECOMPOSE_TAC =
  MP_TAC(ISPEC `SUB_LIST(2,LENGTH l - 2) (l:byte list)`
    S2N_KS_RECV_DECOMPOSE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`es:(int16#byte list)list`; `t:byte list`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`]
    S2N_KS_RECV_SHARES) THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`]
    S2N_KS_RECV_OOD) THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`]
    S2N_KS_RECV_FIRST) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC);;

(* ------------------------------------------------------------------------- *)
(* Case A: an empty vector.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_CASE_A_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TLS_LIST_CLAUSES; APPEND]) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ; option_DISTINCT] THEN
  REWRITE_TAC[S2N_KS_RECV_UNWIND2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[s2n_key_share_curve_gcc13_O2; s2n_key_share_kem_gcc13_O2;
              LENGTH; ARITH_EQ] THEN
  S2N_KS_RECV_PRESERVED_TAC THEN
  S2N_KS_RECV_HRR_SPLIT_TAC `ck0:int64` `cc0:int64` s2n_ks_recv_pathA;;

(* ------------------------------------------------------------------------- *)
(* Case B: the first entry is malformed (the rest t of 1 to 3 bytes, or of a *)
(* key_exchange longer than the bytes left).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_CASE_B_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[TLS_LIST_CLAUSES; APPEND]) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC o check (is_disj o concl)) THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(t:byte list = [])`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `SUB_LIST(2,LENGTH l - 2) (l:byte list) = t` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
    MAP_EVERY UNDISCH_TAC [`~(LENGTH(l:byte list) < 2)`;
      `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) + 2 <= val(wc:int32)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < LENGTH(t:byte list)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(t:byte list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_KS_RECV_PRESERVED_TAC THEN
  MP_TAC(SPECL [`rc:int32`; `wc:int32`; `2`] S2N_KS_RECV_VAL_ADD_LE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)` THEN
    ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub wc (word_add rc (word 2)):int32) = 0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`wc:int32`; `word_add rc (word 2):int32`]
      S2N_KS_RECV_VAL_SUB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`
      THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
      `0 < LENGTH(t:byte list)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_KS_RECV_SP_FACTS_TAC [2284; 2286; 2288; 2296; 2320; 2360; 2368] THEN
  ASM_CASES_TAC `LENGTH(t:byte list) < 2` THENL
   [SUBGOAL_THEN `LENGTH(t:byte list) < 4 /\
                  val(wc:int32) < val(word_add rc (word 2):int32) + 2`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
        `LENGTH(t:byte list) < 2`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    S2N_KS_RECV_TO_HEAD_TAC THEN ARM_STEPS_TAC s2n_ks_recv_ex (38--40) THEN
    s2n_ks_recv_rd_any s2n_ks_recv_u1 `word_add rc (word 2):int32` 41 THEN
    S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add rc (word 4):int32) = val rc + 4` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KS_RECV_VAL_ADD_LE THEN EXISTS_TAC `wc:int32` THEN
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
      `~(LENGTH(t:byte list) < 2)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(t:byte list) < 4` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(wc:int32) < val(word_add rc (word 4):int32) + 2 /\
                  2 <= LENGTH(t:byte list)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
        `LENGTH(t:byte list) < 4`; `~(LENGTH(t:byte list) < 2)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    S2N_KS_RECV_HEAD0_TAC ALL_TAC THEN ARM_STEPS_TAC s2n_ks_recv_ex (38--40)
    THEN
    S2N_KS_RECV_REST_FACTS_TAC `[]:(int16#byte list)list` "s40" [2] THEN
    SUBGOAL_THEN `~(val(wc:int32) < (val(rc:int32) + 2) + 2)` ASSUME_TAC
    THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
        `2 <= LENGTH(t:byte list)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    s2n_ks_recv_rd s2n_ks_recv_u1 `word_add rc (word 2):int32`
      `word_bytereverse(word(tls_num(SUB_LIST(0,2) t))):int16` 41 THEN
    ARM_STEPS_TAC s2n_ks_recv_ex (42--45) THEN
    SUBGOAL_THEN
     `val(wc:int32) < (val(rc:int32) + 4) + 2 /\ val rc + 4 <= val wc`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
        `LENGTH(t:byte list) < 4`; `2 <= LENGTH(t:byte list)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    s2n_ks_recv_rd_any s2n_ks_recv_u2 `word_add rc (word 4):int32` 46 THEN
    S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC;
    SUBGOAL_THEN `LENGTH(t:byte list) < 4 + tls_num(SUB_LIST(2,2) t)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `s2n_get_key_share_gcc13_O2 t = NONE` THEN
      ONCE_REWRITE_TAC[S2N_KS_RECV_ENTRY] THEN
      COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
      POP_ASSUM MP_TAC THEN UNDISCH_TAC `~(LENGTH(t:byte list) < 4)` THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(wc:int32) < (val(rc:int32) + 2) + 2) /\
                  ~(val(wc:int32) < (val(rc:int32) + 4) + 2) /\
                  val rc + 4 <= val wc /\ 2 <= LENGTH(t:byte list) /\
                  4 <= LENGTH(t:byte list)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
        `~(LENGTH(t:byte list) < 4)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_KS_RECV_HEAD0_TAC ALL_TAC THEN ARM_STEPS_TAC s2n_ks_recv_ex (38--40)
    THEN
    S2N_KS_RECV_REST_FACTS_TAC `[]:(int16#byte list)list` "s40" [2;4] THEN
    s2n_ks_recv_rd s2n_ks_recv_u1 `word_add rc (word 2):int32`
      `word_bytereverse(word(tls_num(SUB_LIST(0,2) t))):int16` 41 THEN
    ARM_STEPS_TAC s2n_ks_recv_ex (42--45) THEN
    s2n_ks_recv_rd s2n_ks_recv_u2 `word_add rc (word 4):int32`
      `word_bytereverse(word(tls_num(SUB_LIST(2,2) t))):int16` 46 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
    ARM_STEPS_TAC s2n_ks_recv_ex (47--52) THEN
    SUBGOAL_THEN `tls_num(SUB_LIST(2,2) (t:byte list)) < 65536 /\
                  val(word_add rc (word 6):int32) = val rc + 6`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPEC `SUB_LIST(2,2) (t:byte list)` TLS_NUM_BOUND) THEN
        REWRITE_TAC[LENGTH_SUB_LIST] THEN
        UNDISCH_TAC `4 <= LENGTH(t:byte list)` THEN
        SIMP_TAC[ARITH_RULE `4 <= l ==> MIN 2 (l - 2) = 2`] THEN
        CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC S2N_KS_RECV_VAL_ADD_LE THEN EXISTS_TAC `wc:int32` THEN
        MAP_EVERY UNDISCH_TAC
         [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
          `4 <= LENGTH(t:byte list)`] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(tls_num(SUB_LIST(2,2) (t:byte list)) <=
                    val(word_sub wc (word_add rc (word 6)):int32))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`wc:int32`; `word_add rc (word 6):int32`]
        S2N_KS_RECV_VAL_SUB) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC
         [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
          `4 <= LENGTH(t:byte list)`] THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
        `LENGTH(t:byte list) < 4 + tls_num(SUB_LIST(2,2) t)`;
        `4 <= LENGTH(t:byte list)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; NOCARRY_WORD_SUB;
      MP (SPEC `tls_num(SUB_LIST(2,2) (t:byte list))` S2N_KS_RECV_ZX16)
         (ASSUME `tls_num(SUB_LIST(2,2) (t:byte list)) < 65536`)] THEN
    S2N_RUN_TAC (s2n_ks_recv_ex, [s2n_ks_recv_csub]) THEN S2N_FINAL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Case C: the first entry is well-formed. The lookups of the preferences    *)
(* fail at the first entry (C1), or the main loop runs (C2).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KS_RECV_C_SETUP_TAC =
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < LENGTH(es:(int16#byte list)list)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(es:(int16#byte list)list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub wc (word_add rc (word 2)):int32) = 0) /\
                val(word_add rc (word 2):int32) = val rc + 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`rc:int32`; `wc:int32`; `2`] S2N_KS_RECV_VAL_ADD_LE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`wc:int32`; `word_add rc (word 2):int32`]
      S2N_KS_RECV_VAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `es:(int16#byte list)list` S2N_KS_RECV_COUNT) THEN
    SUBGOAL_THEN `LENGTH(SUB_LIST(2,LENGTH l - 2) (l:byte list)) =
                  val(wc:int32) - val(rc:int32) - 2`
      MP_TAC THENL
     [REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN
      MAP_EVERY UNDISCH_TAC [`~(LENGTH(l:byte list) < 2)`;
        `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `SUB_LIST(2,LENGTH l - 2) (l:byte list)`
      then REWRITE_TAC[th] else failwith "") THEN
    REWRITE_TAC[LENGTH_APPEND] THEN
    UNDISCH_TAC `0 < LENGTH(es:(int16#byte list)list)` THEN ARITH_TAC;
    ALL_TAC];;

(* The entry into the main loop: the prologue *)
let S2N_KS_RECV_ENTRY_TAC =
  S2N_KS_RECV_KEEP_TAC THEN
  S2N_KS_RECV_HEAD0_TAC (RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0])) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; TLS_LIST_CLAUSES; LENGTH; ADD_CLAUSES;
              s2n_key_share_curve_gcc13_O2; s2n_key_share_kem_gcc13_O2] THEN
  ASM_REWRITE_TAC[WORD_ADD; WORD_VAL];;

(* The size of the share as a 16-bit word, from the 32-bit field *)
let S2N_KS_RECV_B16_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && lhs c =
       list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
         [`memory :> bytes32 (word_add stackpointer (word 2328))`; s])
    then ASSUME_TAC(MATCH_MP S2N_KS_RECV_BYTES32_16
           (CONJ th (ASSUME
             `LENGTH(SND(EL i (es:(int16#byte list)list))) < 65536`)))
    else failwith "S2N_KS_RECV_B16_TAC");;

(* The iterations of the search of the hybrid groups that do not stop *)
let S2N_KS_RECV_KEM_ITERS_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j < m2 /\ j + 1 < nk` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`j < (if m2 < nk then m2 else nk - 1)`;
                           `m2 <= nk`; `~(nk = 0)`] THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      free_in `m2:num` (concl th) && is_imp(snd(dest_forall(concl th)))
    then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < m2`))
    else failwith "") THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`j + 1 < nk`; `nk <= 4`] THEN ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   (map S2N_KS_RECV_KEM_ITER_TAC (0--2));;

(* The shares of the matched hybrid group m2: the size mismatch, the curve *)
(* none (the KEM's share only), the KEM's share first, the curve's first  *)
let S2N_KS_RECV_KPARSE_TAC =
  let kf_paths = [`0`,s2n_ks_recv_pk; s2n_ks_recv_pk,s2n_ks_recv_cs]
  and ef_paths = [`0`,s2n_ks_recv_cs; s2n_ks_recv_cs,s2n_ks_recv_pk]
  and w0 = `word 0:int32` and wpk = mk_comb(`word:num->int32`,s2n_ks_recv_pk)
  and wcs = mk_comb(`word:num->int32`,s2n_ks_recv_cs) in
  S2N_KS_RECV_KPARSE_PRE_TAC THEN
  ASM_CASES_TAC (mk_eq(s2n_ks_recv_lenk,
                       mk_binop `(+):num->num->num` s2n_ks_recv_cs
                         s2n_ks_recv_pk)) THENL
   [FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th =
      mk_eq(s2n_ks_recv_lenk,
            mk_binop `(+):num->num->num` s2n_ks_recv_cs s2n_ks_recv_pk)))
    THEN
    ASM_CASES_TAC (mk_eq(`word (pc + 1017488):int64`,s2n_ks_recv_kcvi)) THENL
     [ASM_CASES_TAC (s2n_ks_recv_kvt `0`) THEN
      S2N_KS_RECV_KPATH_TAC (w0,`0`) (w0,`0`) [`0`,s2n_ks_recv_pk];
      ASM_CASES_TAC `bit 0 ((kfirst:num->byte) m2)` THENL
       [ASM_CASES_TAC (s2n_ks_recv_kvt `0`) THENL
         [ASM_CASES_TAC (s2n_ks_recv_pvt s2n_ks_recv_pk) THEN
          S2N_KS_RECV_KPATH_TAC (w0,`0`) (wpk,s2n_ks_recv_pk) kf_paths;
          S2N_KS_RECV_KPATH_TAC (w0,`0`) (wpk,s2n_ks_recv_pk) kf_paths];
        ASM_CASES_TAC (s2n_ks_recv_pvt `0`) THENL
         [ASM_CASES_TAC (s2n_ks_recv_kvt s2n_ks_recv_cs) THEN
          S2N_KS_RECV_KPATH_TAC (wcs,s2n_ks_recv_cs) (w0,`0`) ef_paths;
          S2N_KS_RECV_KPATH_TAC (wcs,s2n_ks_recv_cs) (w0,`0`) ef_paths]]];
    S2N_KS_RECV_KMISMATCH_TAC];;

(* Facts for the main loop, before ENSURES_WHILE_UP_TAC *)
let S2N_KS_RECV_C2_SETUP_TAC =
  S2N_KS_RECV_MP_COND_TAC `~(ep:int64 = word 0)` THEN
  ABBREV_TAC `ka = \j. ~((kg:num->int64) j = word 0) /\
                       ~((kcv:num->int64) j = word 0) /\
                       ~((kkm:num->int64) j = word 0) /\
                       ~((knid:num->int32) j = word 0)` THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  S2N_KS_RECV_PRESERVED_TAC THEN
  S2N_KS_RECV_FRAME_TAC THEN S2N_KS_RECV_KEEPJ_TAC THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  SUBGOAL_THEN
   `LENGTH(l:byte list) - 2 = LENGTH(tls_list tls_key_share_entry
      (es:(int16#byte list)list)) + LENGTH(t:byte list)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) &&
        lhs(concl th) = `SUB_LIST(2,LENGTH l - 2) (l:byte list)`
      then MP_TAC(AP_TERM `LENGTH:byte list->num` th) else failwith "") THEN
    REWRITE_TAC[LENGTH_SUB_LIST; LENGTH_APPEND; MIN; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(es:(int16#byte list)list) < 16384` ASSUME_TAC THENL
   [MP_TAC(ISPEC `es:(int16#byte list)list` S2N_KS_RECV_COUNT) THEN
    MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) - 2 = LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list)`;
      `LENGTH(l:byte list) - 2 = n`; `n < 65536`] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_KS_RECV_SP_FACTS_TAC [2284; 2286; 2288; 2296; 2320; 2360; 2368] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `2160`] S2N_KS_RECV_SP_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  SUBGOAL_THEN `2128 <= val(word_add stackpointer (word 2160):int64)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `2160 <= val(word_add stackpointer (word 2160):int64)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 648):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KS_RECV_ADD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

(* The iteration for the entry i: the entry and the ECC preferences, the    *)
(* curves, the hybrid groups                                                *)
let S2N_KS_RECV_S1SEG_TAC =
  S2N_KS_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_KS_RECV_ENTRY_FACTS_TAC "s0" `i:num` `cur:int32` THEN
  S2N_KS_RECV_S1_TAC 0 `cur:int32` `FST(EL i (es:(int16#byte list)list))`
    `SND(EL i (es:(int16#byte list)list))` THEN
  ARM_STEPS_TAC s2n_ks_recv_ex (46--48) THEN
  S2N_PC_TAC[VAL_EQ_0] THEN S2N_KS_RECV_B16_TAC "s48" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_KS_RECV_ZX_ZX_16; WORD_ADD_0;
    MP (SPEC `i:num` S2N_KS_RECV_COUNT_STEP) (ASSUME `i + 1 < 65536`)]) THEN
  S2N_FINAL_TAC;;

let S2N_KS_RECV_KEMSEG_TAC =
  S2N_KS_RECV_KEM_SETUP_TAC THEN
  ASM_CASES_TAC `nk = 0` THENL
   [SUBGOAL_THEN `m2 = 0` ASSUME_TAC THENL
     [UNDISCH_TAC `m2 <= nk` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_KS_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN
    S2N_KS_RECV_RUNSUB_TAC s2n_ks_recv_kem0_subs [0x414d0; 0x413cc]
      s2n_ks_recv_kem_thss THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_KS_RECV_ZX_ZX_16]) THEN
    S2N_FINAL_TAC THEN ASM_REWRITE_TAC[LT_REFL];
    ENSURES_SEQUENCE_TAC `pc + 0x413cc` (s2n_ks_recv_at s2n_ks_recv_K `0`)
    THEN CONJ_TAC THENL
     [S2N_KS_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC s2n_ks_recv_ex [1] THEN
      S2N_KS_RECV_RUNSUB_TAC s2n_ks_recv_kem0_subs [0x414d0; 0x413cc]
        s2n_ks_recv_kem_thss THEN
      RULE_ASSUM_TAC(REWRITE_RULE[S2N_KS_RECV_ZX_ZX_16]) THEN
      S2N_FINAL_TAC;
      MATCH_MP_TAC(BETA_RULE(ISPECL
        [`if m2 < nk then m2 else nk - 1`; s2n_ks_recv_wpK]
        S2N_KS_RECV_WHILE)) THEN
      CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC; CONJ_TAC] THENL
       [S2N_KS_RECV_KEM_ITERS_TAC;
        S2N_KS_RECV_KEM_FINAL_TAC S2N_KS_RECV_KPARSE_TAC]]];;

let S2N_KS_RECV_BODY_TAC =
  S2N_KS_RECV_BODY_SETUP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x41294` s2n_ks_recv_B1 THEN CONJ_TAC THENL
   [S2N_KS_RECV_S1SEG_TAC;
    ENSURES_SEQUENCE_TAC `pc + 0x41350` s2n_ks_recv_B2 THEN CONJ_TAC THENL
     [S2N_KS_RECV_ECC_TAC; S2N_KS_RECV_KEMSEG_TAC]];;

let S2N_KS_RECV_EXIT_TAC =
  S2N_KS_RECV_EXIT_FACTS_TAC THEN
  ASM_CASES_TAC `t:byte list = []` THENL
   [S2N_KS_RECV_EXIT_END_TAC;
    S2N_KS_RECV_EXIT_REST_TAC THEN S2N_KS_RECV_EXIT_REST_PATHS_TAC];;

let S2N_KS_RECV_C2_TAC =
  S2N_KS_RECV_C2_SETUP_TAC THEN
  ENSURES_WHILE_UP_TAC `LENGTH(es:(int16#byte list)list)` `pc + 0x411f0`
    `pc + 0x414d0` s2n_ks_recv_INV THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    S2N_KS_RECV_ENTRY_TAC;
    S2N_KS_RECV_BODY_TAC;
    S2N_KS_RECV_BACK_TAC;
    S2N_KS_RECV_EXIT_TAC];;

let S2N_KS_RECV_CASE_C_TAC =
  S2N_KS_RECV_C_SETUP_TAC THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_KS_RECV_C1_PATH_TAC; ALL_TAC] THEN
  S2N_KS_RECV_MP_COND_TAC `~(config:int64 = word 0)` THEN
  ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    S2N_KS_RECV_C1_PATH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `policy = if override = word 0 then cpolicy else override:int64`
  THEN ASM_REWRITE_TAC[] THEN
  S2N_KS_RECV_MP_COND_TAC
   `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` THEN
  ASM_CASES_TAC `ep:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_KS_RECV_C1_PATH_TAC; S2N_KS_RECV_C2_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KS_RECV_INTRO_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_KS_RECV_NULL_CONN_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `extension:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_KS_RECV_NULL_EXT_TAC; ALL_TAC] THEN
  S2N_KS_RECV_START_TAC THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN ASM_REWRITE_TAC[] THENL
   [S2N_KS_RECV_SHORT_TAC; ALL_TAC] THEN
  S2N_KS_RECV_LEN_TAC THEN S2N_KS_RECV_DECOMPOSE_TAC THEN
  ASM_CASES_TAC `es:(int16#byte list)list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_CASES_TAC `t:byte list = []` THENL
     [S2N_KS_RECV_CASE_A_TAC; S2N_KS_RECV_CASE_B_TAC];
    S2N_KS_RECV_CASE_C_TAC]);;
