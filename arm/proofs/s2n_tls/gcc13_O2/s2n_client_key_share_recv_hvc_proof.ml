(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_client_key_share_recv_hvc_spec.ml: the proof *)
(* of s2n_client_key_share_recv_kv_proof.ml (read its header for the         *)
(* structure: the NULL tests, the cases A, B and C, the main loop over the   *)
(* entries with the searches of the curves and of the hybrid groups, the     *)
(* allocator's tactics, the value of the client's key carried through the    *)
(* loop) with the verdicts of the library carried through it. The            *)
(* invariant of the loop has one more conjunct, s2n_hvck_ver V es i vc: the  *)
(* verdicts vc of the first i entries are those of the model V (as an atom,  *)
(* since the tactics that fix the existentials would substitute an equation  *)
(* about the variable vc); the iteration for the entry i has the verdict bc  *)
(* (s2n_hvck_bit V es i bc: it is V of the entry) and the facts V g k or     *)
(* ~V g k come from the decoder of the point with the verdict of the         *)
(* library (S2N_HVCK_VERDICT_TAC): an entry that is not parsed has the       *)
(* verdict V as well (the fold of the entries does not use it).              *)
(* The theorem with the contracts of the callees discharged follows as for   *)
(* the kv version, with the lemma of the decoder with the verdict.           *)
(* The invariant has one more atom, s2n_hvck_bk: when there are no hybrid    *)
(* groups (nk = 0) the client's KEM blobs and KEM key slot are those of the  *)
(* entry (the clause of the postcondition); the paths of the groups (nk is   *)
(* not 0) have no such fact to keep.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_hvc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_hvc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_hvc_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* Lists and the decoders: sublists, the decoder of an entry unfolded, the   *)
(* decomposition of the bytes of the vector into the well-formed entries es  *)
(* and a rest t that is empty or malformed (unique), and the decoder of the  *)
(* function in those terms (S2N_HVCK_SHARES).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_HVCK_SUB_LIST_APPEND_LEFT = prove
 (`!(l1:A list) l2 k m.
     k + m <= LENGTH l1 ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k,m) l1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC; CONS_11] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_HVCK_SPLIT3 = prove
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

let S2N_HVCK_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n k m.
     k + m <= n /\ j + n <= LENGTH l
     ==> SUB_LIST(k,m) (SUB_LIST(j,n) l) = SUB_LIST(j + k,m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `j:num`; `n:num`] S2N_HVCK_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,j) (l:A list)) = j /\
                LENGTH(SUB_LIST(j,n) (l:A list)) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o
    LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[S2N_HVCK_SUB_LIST_APPEND_RIGHT] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_HVCK_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[]);;

(* The entry decoder unfolded *)
let S2N_HVCK_ENTRY = prove
 (`!t. s2n_get_key_share_gcc13_O2 t =
       if LENGTH t < 4 \/ LENGTH t < 4 + tls_num(SUB_LIST(2,2) t) then NONE
       else SOME((word(tls_num(SUB_LIST(0,2) t)),
                  SUB_LIST(4,tls_num(SUB_LIST(2,2) t)) t),
                 SUB_LIST(4 + tls_num(SUB_LIST(2,2) t),
                          LENGTH t - (4 + tls_num(SUB_LIST(2,2) t))) t)`,
  let sub_tac =
    W(MP_TAC o PART_MATCH (lhand o rand) S2N_HVCK_SUB_LIST_SUB_LIST o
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

let S2N_HVCK_DEC =
  REWRITE_RULE[tls_decodes] S2N_GET_KEY_SHARE_GCC13_O2_DECODES;;

let S2N_HVCK_ENC_LENGTH = prove
 (`!e. 4 <= LENGTH(tls_key_share_entry e)`,
  REWRITE_TAC[FORALL_PAIR_THM; tls_key_share_entry; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_HVCK_SOME = prove
 (`!opt:(A#B)option. ~(opt = NONE) ==> ?x r. opt = SOME(x,r)`,
  MESON_TAC[cases "option"; PAIR]);;

let S2N_HVCK_DECOMPOSE = prove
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
    (X_CHOOSE_THEN `r:byte list` MP_TAC) o MATCH_MP S2N_HVCK_SOME) THEN
  REWRITE_TAC[S2N_HVCK_DEC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:byte list`) THEN ANTS_TAC THENL
   [MP_TAC(ISPEC `x:int16#byte list` S2N_HVCK_ENC_LENGTH) THEN
    UNDISCH_TAC `LENGTH(c:byte list) < SUC n` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`es:(int16#byte list)list`; `t:byte list`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`CONS (x:int16#byte list) es`; `t:byte list`] THEN
  ASM_REWRITE_TAC[TLS_LIST_CLAUSES; ALL; GSYM APPEND_ASSOC]);;

let S2N_HVCK_DEC_ENTRY = prove
 (`!h r. s2n_key_share_wf_gcc13_O2 h
         ==> s2n_get_key_share_gcc13_O2 (APPEND (tls_key_share_entry h) r) =
             SOME(h,r)`,
  MESON_TAC[S2N_HVCK_DEC]);;

let S2N_HVCK_NOT_MALFORMED = prove
 (`!h r. s2n_key_share_wf_gcc13_O2 h
         ==> ~(APPEND (tls_key_share_entry h) r = []) /\
             ~(s2n_get_key_share_gcc13_O2 (APPEND (tls_key_share_entry h) r) =
               NONE)`,
  REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `APPEND (tls_key_share_entry h) (r:byte list) = []` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_APPEND] THEN
    MP_TAC(ISPEC `h:int16#byte list` S2N_HVCK_ENC_LENGTH) THEN ARITH_TAC;
    MP_TAC(ISPECL [`APPEND (tls_key_share_entry h) (r:byte list)`;
                   `h:int16#byte list`; `r:byte list`] S2N_HVCK_DEC) THEN
    ASM_REWRITE_TAC[option_DISTINCT]]);;

let S2N_HVCK_UNIQUE = prove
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
    DISJ1_TAC THEN ASM_SIMP_TAC[S2N_HVCK_NOT_MALFORMED];
    split THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT DISCH_TAC THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[S2N_HVCK_NOT_MALFORMED];
    REWRITE_TAC[CONS_11] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    SUBGOAL_THEN `(h:int16#byte list) = h' /\
                  APPEND (tls_list tls_key_share_entry t) (t1:byte list) =
                  APPEND (tls_list tls_key_share_entry t') t2`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:int16#byte list`;
                     `APPEND (tls_list tls_key_share_entry t) (t1:byte list)`]
       S2N_HVCK_DEC_ENTRY) THEN
      MP_TAC(ISPECL [`h':int16#byte list`;
                     `APPEND (tls_list tls_key_share_entry t') (t2:byte list)`]
       S2N_HVCK_DEC_ENTRY) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        can (find_term ((=) `tls_key_share_entry`)) (lhs(concl th))
        then SUBST1_TAC th else failwith "") THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_HVCK_GET_LIST =
  let th = MP (ISPECL [`s2n_get_key_share_gcc13_O2`; `tls_key_share_entry`;
                       `s2n_key_share_wf_gcc13_O2`] TLS_GET_LIST)
    (CONJ S2N_GET_KEY_SHARE_GCC13_O2_DECODES
      (prove(`!x. s2n_key_share_wf_gcc13_O2 x
                  ==> ~(tls_key_share_entry x = [])`,
             GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
             MP_TAC(SPEC `x:int16#byte list` S2N_HVCK_ENC_LENGTH) THEN
             ARITH_TAC))) in
  GEN_ALL(REWRITE_RULE[LE_REFL]
   (SPECL [`LENGTH(c:byte list)`; `c:byte list`] th));;

let S2N_HVCK_VECTOR = prove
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

let S2N_HVCK_SHARES = prove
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
  MP_TAC(SPEC `l:byte list` S2N_HVCK_VECTOR) THEN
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
    REWRITE_TAC[S2N_HVCK_GET_LIST] THEN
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
    (X_CHOOSE_THEN `r:byte list` MP_TAC) o MATCH_MP S2N_HVCK_SOME) THEN
  REWRITE_TAC[S2N_HVCK_GET_LIST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`es:(int16#byte list)list`; `t:byte list`;
                 `xs:(int16#byte list)list`; `[]:byte list`]
    S2N_HVCK_UNIQUE) THEN
  ASM_REWRITE_TAC[APPEND_NIL]);;

let S2N_HVCK_SHORT_NONE = prove
 (`!t. LENGTH t < 4 ==> s2n_get_key_share_gcc13_O2 t = NONE`,
  SIMP_TAC[S2N_HVCK_ENTRY]);;

let S2N_HVCK_OOD = prove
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
      S2N_HVCK_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[S2N_HVCK_SHORT_NONE];
      DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`es:(int16#byte list)list`; `t:byte list`] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HVCK_FIRST = prove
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
  ASM_SIMP_TAC[S2N_HVCK_SHORT_NONE; LENGTH; ARITH;
               S2N_HVCK_NOT_MALFORMED]);;

let S2N_HVCK_COUNT = prove
 (`!es. 4 * LENGTH es <= LENGTH(tls_list tls_key_share_entry es)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LE_REFL;
              MULT_CLAUSES] THEN
  MP_TAC(ISPEC `h:int16#byte list` S2N_HVCK_ENC_LENGTH) THEN
  POP_ASSUM MP_TAC THEN ARITH_TAC);;

let S2N_HVCK_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) xs ys.
     tls_list e (APPEND xs ys) = APPEND (tls_list e xs) (tls_list e ys)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_HVCK_SPLIT_EL = prove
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

let S2N_HVCK_SUB_LIST_SUC = prove
 (`!(l:A list) i.
     i < LENGTH l
     ==> SUB_LIST(0,i + 1) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES; SUB_LIST_1] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The verdicts of the library on the entries, as atoms: s2n_hvck_ver V es   *)
(* i vc says that vc is the vector of the verdicts V of the first i entries  *)
(* es, and s2n_hvck_bit V es i b that b is the verdict V of the entry i      *)
(* (equations about the ghost variables vc and bc are not used, since the    *)
(* tactics that fix existentials would substitute them).                     *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_ver = new_definition
 `s2n_hvck_ver (V:int16->byte list->bool) (es:(int16#byte list)list) (i:num)
               (vc:bool list) <=>
    MAP (\(g:int16,k:byte list). V g k) (SUB_LIST(0,i) es) = vc`;;

let s2n_hvck_bit = new_definition
 `s2n_hvck_bit (V:int16->byte list->bool) (es:(int16#byte list)list) (i:num)
               (b:bool) <=>
    V (FST(EL i es)) (SND(EL i es)) = b`;;

let S2N_HVCK_VER_0 = prove
 (`!(V:int16->byte list->bool) (es:(int16#byte list)list).
     s2n_hvck_ver V es 0 []`,
  REWRITE_TAC[s2n_hvck_ver; SUB_LIST_CLAUSES; MAP]);;

let S2N_HVCK_MAP_V = prove
 (`!(V:int16->byte list->bool) (e:int16#byte list).
     (\(g:int16,k:byte list). V g k) e = V (FST e) (SND e)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]);;

let S2N_HVCK_VER_STEP = prove
 (`!(V:int16->byte list->bool) (es:(int16#byte list)list) i vc b.
     i < LENGTH es /\ s2n_hvck_ver V es i vc /\ s2n_hvck_bit V es i b
     ==> s2n_hvck_ver V es (i + 1) (APPEND vc [b])`,
  REWRITE_TAC[s2n_hvck_ver; s2n_hvck_bit] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP S2N_HVCK_SUB_LIST_SUC) THEN
  REWRITE_TAC[MAP_APPEND; MAP; S2N_HVCK_MAP_V] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HVCK_VER_ALL = prove
 (`!(V:int16->byte list->bool) (es:(int16#byte list)list) vc.
     (vc = MAP (\(g:int16,k:byte list). V g k) es) <=>
     s2n_hvck_ver V es (LENGTH es) vc`,
  REWRITE_TAC[s2n_hvck_ver; SUB_LIST_LENGTH] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The client's KEM blobs and KEM key slot against those of the entry, as an *)
(* atom as well: s2n_hvck_bk nk cb1 cb2 cb3 kce kb1 kb2 kb3 kce0 says that   *)
(* with no hybrid group (nk = 0) they are unchanged. It holds at the entry   *)
(* and for the blobs that a group changes (nk is not 0).                     *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_bk = new_definition
 `s2n_hvck_bk (nk:num) (cb1:num) (cb2:num) (cb3:num) (kce:int64)
              (kb1:num) (kb2:num) (kb3:num) (kce0:int64) <=>
    (nk = 0 ==> cb1 = kb1 /\ cb2 = kb2 /\ cb3 = kb3 /\ kce = kce0)`;;

let S2N_HVCK_BK_REFL = prove
 (`!(nk:num) (a:num) (b:num) (c:num) (d:int64).
     s2n_hvck_bk nk a b c d a b c d`,
  REWRITE_TAC[s2n_hvck_bk]);;

let S2N_HVCK_BK_NEW = prove
 (`!(nk:num) (a:num) (b:num) (c:num) (d:int64)
    (e:num) (f:num) (g:num) (h:int64).
     ~(nk = 0) ==> s2n_hvck_bk nk a b c d e f g h`,
  REWRITE_TAC[s2n_hvck_bk] THEN MESON_TAC[]);;

(* A goal s2n_hvck_bk .. that a path leaves: it is an assumption, or the     *)
(* case is that of the hybrid groups (nk is not 0).                          *)

let S2N_HVCK_BK_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_HVCK_BK_NEW THEN FIRST_ASSUM ACCEPT_TAC];;

(* In the case nk = 0 the assumption s2n_hvck_bk nk .. as s2n_hvck_bk 0 ..: *)
(* the simulation rewrites the goal with nk = 0, but not the assumptions.    *)

let S2N_HVCK_BK0_TAC =
  FIRST_ASSUM(fun bth ->
    match strip_comb(concl bth) with
      Const("s2n_hvck_bk",_),_ ->
        FIRST_ASSUM(fun nth ->
          if concl nth = `(nk:num) = 0`
          then ASSUME_TAC(REWRITE_RULE[nth] bth)
          else failwith "S2N_HVCK_BK0_TAC")
    | _ -> failwith "S2N_HVCK_BK0_TAC");;

(* ------------------------------------------------------------------------- *)
(* Byte lists in memory (as in s2n_client_supported_groups_recv_proof.ml),   *)
(* the 16-bit fields of an entry, the folds over the first i + 1 entries,    *)
(* and the bytes of the entry i and of the rest t in memory.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_HVCK_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_HVCK_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HVCK_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_HVCK_SPLIT3) THEN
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
  REWRITE_TAC[S2N_HVCK_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_HVCK_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_HVCK_BYTEREVERSE = prove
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

let S2N_HVCK_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_HVCK_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_HVCK_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_HVCK_BYTELIST_SUB th) THEN
    ASSUME_TAC(MATCH_MP S2N_HVCK_BYTELIST_LENGTH (CONJUNCT1 th))
    THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_HVCK_LENGTH_EQ_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_HVCK_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; S2N_HVCK_BYTEREVERSE] THEN
  ARITH_TAC);;

(* The folds over the first i + 1 entries, with their verdicts *)
let S2N_HVCK_CURVE_APPEND = prove
 (`!nc cp cid csz cslot xs ys cc.
     s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc (APPEND xs ys) =
     s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot
      (s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc xs) ys`,
  REPLICATE_TAC 5 GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_key_share_curve_gcc13_O2]);;

let S2N_HVCK_KEM_APPEND = prove
 (`!none nk kg kav kid kcv kkm kcs kpk kslot xs ys st.
     s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot st
       (APPEND xs ys) =
     s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot
      (s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot st
         xs) ys`,
  REPLICATE_TAC 10 GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_key_share_kem_gcc13_O2]);;

let S2N_HVCK_ZIP_SNOC = prove
 (`!(l:(int16#byte list)list) vs e b.
     LENGTH vs = LENGTH l
     ==> s2n_key_share_zip_gcc13_O2 (APPEND l [e]) (APPEND vs [b]) =
         APPEND (s2n_key_share_zip_gcc13_O2 l vs) [FST e,SND e,b]`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; APPEND; s2n_key_share_zip_gcc13_O2; HD; TL; NOT_SUC;
              SUC_INJ; ARITH_RULE `~(0 = SUC n)`] THEN
  ASM_SIMP_TAC[]);;

let S2N_HVCK_SUB_LIST_EXACT = prove
 (`!(p:A list) l m. LENGTH p = m ==> SUB_LIST(0,m) (APPEND p l) = p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A list`; `l:A list`; `0`; `m:num`]
    S2N_HVCK_SUB_LIST_APPEND_LEFT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]);;

let S2N_HVCK_ENTRY_SPLIT = prove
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
   [MATCH_MP S2N_HVCK_SPLIT_EL th]) THEN
  REWRITE_TAC[S2N_HVCK_TLS_LIST_APPEND; TLS_LIST_CLAUSES] THEN
  SUBST1_TAC(ISPEC `EL i (es:(int16#byte list)list)` (GSYM PAIR)) THEN
  REWRITE_TAC[tls_key_share_entry; tls_vector; GSYM APPEND_ASSOC]);;

let S2N_HVCK_ENTRY_BYTES = prove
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
    ASSUME_TAC(MATCH_MP S2N_HVCK_ENTRY_SPLIT th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HVCK_SUB_LIST_SUC) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_HVCK_TLS_LIST_APPEND; TLS_LIST_CLAUSES; APPEND_NIL;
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
    REWRITE_TAC[S2N_HVCK_SUB_LIST_APPEND_RIGHT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `2`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC S2N_HVCK_SUB_LIST_EXACT THEN
    REWRITE_TAC[LENGTH_TLS_U16];
    FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `2`]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`tls_u16 g`; `APPEND (tls_uint 2 (LENGTH(k:byte list)))
                     (APPEND k Z)`; `0`; `2`]
      S2N_HVCK_SUB_LIST_APPEND_RIGHT) THEN
    REWRITE_TAC[LENGTH_TLS_U16; ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC S2N_HVCK_SUB_LIST_EXACT THEN
    REWRITE_TAC[LENGTH_TLS_UINT];
    FIRST_X_ASSUM(MP_TAC o SPECL [`4`; `LENGTH(k:byte list)`]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`APPEND (tls_u16 g) (tls_uint 2 (LENGTH(k:byte list)))`;
                   `APPEND (k:byte list) Z`; `0`; `LENGTH(k:byte list)`]
      S2N_HVCK_SUB_LIST_APPEND_RIGHT) THEN
    REWRITE_TAC[LENGTH_TLS_U16; LENGTH_TLS_UINT; LENGTH_APPEND; ADD_CLAUSES;
                GSYM APPEND_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC S2N_HVCK_SUB_LIST_EXACT THEN REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `l:byte list`
      then GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th] else failwith "") THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT] THEN
    ARITH_TAC;
    ARITH_TAC]);;

let S2N_HVCK_ENTRY_WF = prove
 (`!es i. ALL s2n_key_share_wf_gcc13_O2 es /\ i < LENGTH es
          ==> LENGTH(SND(EL i es)) < 65536`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(ISPEC `EL i (es:(int16#byte list)list)` (GSYM PAIR)) THEN
  REWRITE_TAC[s2n_key_share_wf_gcc13_O2; tls_bounded] THEN ARITH_TAC);;

let S2N_HVCK_ENTRY_MEM = prove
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
    S2N_HVCK_ENTRY_WF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`;
                `i:num`] S2N_HVCK_ENTRY_BYTES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `off = LENGTH(tls_list tls_key_share_entry
                            (SUB_LIST(0,i) (es:(int16#byte list)list)))` THEN
  ABBREV_TAC `g = FST(EL i (es:(int16#byte list)list))` THEN
  ABBREV_TAC `k = SND(EL i (es:(int16#byte list)list))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HVCK_BYTELIST_LENGTH) THEN
  SUBGOAL_THEN
   `!j. word_add bdata (word(val(rc:int32) + j)):int64 =
        word_add (word_add bdata (word(val rc))) (word j)`
   (fun th -> REWRITE_TAC[th; GSYM ADD_ASSOC]) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                  `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                  `2 + off`; `s:armstate`] S2N_HVCK_BYTES16) THEN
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
                  `2 + off + 2`; `s:armstate`] S2N_HVCK_BYTES16) THEN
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
      S2N_HVCK_BYTELIST_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_ARITH_TAC]);;

let S2N_HVCK_REST_MEM = prove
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
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HVCK_BYTELIST_LENGTH) THEN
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
    REWRITE_TAC[S2N_HVCK_SUB_LIST_APPEND_RIGHT];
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
                  `2 + off`; `s:armstate`] S2N_HVCK_BYTES16) THEN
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
                  `2 + off + 2`; `s:armstate`] S2N_HVCK_BYTES16) THEN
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

let S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_key_share_recv"; "plt_tls_get_addr"];;

let s2n_hvck_ex = S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_EXEC;;

let s2n_hvck_cstrace = S2N_CALCULATE_STACKTRACE_TAC s2n_hvck_ex;;

let s2n_hvck_csub =
  (layout "s2n_calculate_stacktrace",
   (fun k -> s2n_hvck_cstrace [`pc:num`; `read X30 s`] k));;

let s2n_hvck_sim th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_hvck_ex, th);;

(* S2N_SUBROUTINE_SIM_TAC with the conditions also tried by the            *)
(* assumptions, and the ones left printed                                  *)
let s2n_hvck_sim2 th =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] th
  and execth = s2n_hvck_ex in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) -> if is_imp(lhand w) then
     ANTS_TAC THENL
      [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
       ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
       TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
       (FIRST_ASSUM ACCEPT_TAC ORELSE
        NONOVERLAPPING_TAC ORELSE
        DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
        DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
        (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
        W(fun (_,g) -> print_string "SIM2 condition left: ";
                       print_term g; print_newline(); NO_TAC));
       ALL_TAC]
     else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "s2n_hvck_sim2: could not discharge the precondition"));;

let S2N_HVCK_SP_NONZERO = prove
 (`!sp:int64 k. 3600 <= val(word_add sp (word 3600)) /\ 0 < k /\ k <= 3600
                ==> ~(word_add sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                                  DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ 3600 MOD 2 EXP 64 = 3600`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + 3600 < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + k) MOD 2 EXP 64 = val sp + k`
     SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `3600 <= (val(sp:int64) + 3600) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + 3600) MOD 2 EXP 64 = (val sp + 3600) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_HVCK_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_HVCK_PRESERVED_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
  ALLOC_PRESERVED_TAC "x25_init" `X25` THEN
  ALLOC_PRESERVED_TAC "x26_init" `X26` THEN
  ALLOC_PRESERVED_TAC "x27_init" `X27` THEN
  ALLOC_PRESERVED_TAC "x28_init" `X28`;;

(* ------------------------------------------------------------------------- *)
(* The length of the vector (the first s2n_stuffer_read_uint16), the head of *)
(* the main loop, and the checks of a HelloRetryRequest after the last entry *)
(* (the path of an empty vector).                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_ru16_0 = s2n_hvck_sim
  S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`extension:int64`; `word_add stackpointer (word 3418):int64`;
   `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
   `read (memory :> bytes16(word_add bdata (word(val(rc:int32))))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_HVCK_LEN16 = prove
 (`!(bdata:int64) (rc:int32) (wc:int32) l s.
     read (memory :> bytelist(word_add bdata (word(val rc)),val wc - val rc))
          s = l /\
     2 <= LENGTH l
     ==> read (memory :> bytes16(word_add bdata (word(val rc)))) s =
         word_bytereverse(word(tls_num(SUB_LIST(0,2) l)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HVCK_BYTELIST_LENGTH) THEN
  MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                `val(wc:int32) - val(rc:int32)`; `l:byte list`; `0`;
                `s:armstate`] S2N_HVCK_BYTES16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL; WORD_BYTEREVERSE_BYTEREVERSE]);;

let S2N_HVCK_ZX16 = prove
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

let S2N_HVCK_VAL_SUB = prove
 (`!x y:int32. val y <= val x ==> val(word_sub x y) = val x - val y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HVCK_VAL_ADD = prove
 (`!x:int32 k. val x + k < 2 EXP 32 ==> val(word_add x (word k)) = val x + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let S2N_HVCK_LENGTH_TEST = prove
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
   [MATCH_MP_TAC S2N_HVCK_VAL_ADD THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (rc:int32) (word 2)) <= val(wc:int32)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_HVCK_VAL_SUB; S2N_HVCK_ZX16] THEN ARITH_TAC);;

let S2N_HVCK_LENGTH_BOUND = prove
 (`!l:byte list. ~(LENGTH l < 2) ==> tls_num(SUB_LIST(0,2) l) < 65536`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 2) ==> MIN 2 (l - 0) = 2`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let s2n_hvck_ru16_1 = s2n_hvck_sim
  S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`extension:int64`; `word_add stackpointer (word 3418):int64`;
   `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
   `word_bytereverse(word n:int16)`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_HVCK_LEN16_TAC =
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `l:byte list`
    then MP_TAC(MATCH_MP S2N_HVCK_LEN16 (CONJ th
            (MP (ARITH_RULE `~(LENGTH(l:byte list) < 2) ==> 2 <= LENGTH l`)
                (ASSUME `~(LENGTH(l:byte list) < 2)`))))
    else failwith "") THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_HVCK_HEAD_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HVCK_LEN16_TAC THEN
  ARM_STEPS_TAC s2n_hvck_ex (1--12) THEN s2n_hvck_ru16_1 13 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
  ARM_STEPS_TAC s2n_hvck_ex (14--18) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64;
    MP (SPEC `n:num` S2N_HVCK_ZX16) (ASSUME `n < 65536`)]) THEN
  ARM_STEPS_TAC s2n_hvck_ex [19];;

let S2N_HVCK_UNWIND2 = prove
 (`!P (a:A) (b:B). (!x y. a = x /\ b = y ==> P x y) <=> P a b`,
  MESON_TAC[]);;

let s2n_hvck_ishrr_tac = s2n_hvck_sim
  S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
   `htype:int32`; `pc:num`; `read X30 s`; `read SP s`];;

let s2n_hvck_sethrr_tac = s2n_hvck_sim
  S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
   `htype:int32`; `sm:int32`; `eds:int32`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_hvck_hrr_subs =
  [s2n_hvck_csub;
   layout "s2n_is_hello_retry_handshake", s2n_hvck_ishrr_tac;
   layout "s2n_set_hello_retry_required", s2n_hvck_sethrr_tac];;

let S2N_HVCK_HRR_SPLIT_TAC ck cc (path:tactic) =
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

let S2N_HVCK_WC_EQ_TAC =
  SUBGOAL_THEN `word_add rc (word 2):int32 = wc` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`rc:int32`; `2`] S2N_HVCK_VAL_ADD) THEN
    UNDISCH_TAC `SUB_LIST(2,LENGTH l - 2) (l:byte list) = []` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_SUB_LIST] THEN
    MAP_EVERY UNDISCH_TAC [`~(LENGTH(l:byte list) < 2)`;
      `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) + 2 <= val(wc:int32)`; `val(wc:int32) < 2 EXP 32`] THEN
    ARITH_TAC;
    ALL_TAC];;

let s2n_hvck_pathA =
  S2N_HVCK_HEAD_TAC THEN S2N_PC_TAC[] THEN S2N_HVCK_WC_EQ_TAC THEN
  ARM_STEPS_TAC s2n_hvck_ex (20--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ARM_STEPS_TAC s2n_hvck_ex (28--32) THEN
  S2N_RUN_TAC (s2n_hvck_ex, s2n_hvck_hrr_subs) THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* Reading the entry at the cursor cur: its code and the length of its share *)
(* (s2n_stuffer_read_uint16), the share (s2n_stuffer_raw_read,               *)
(* s2n_blob_init, s2n_stuffer_init, s2n_stuffer_skip_write) and the ECC      *)
(* preferences, with the facts of a path up to them (S2N_HVCK_S1_TAC).       *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_VAL_ADD_LE = prove
 (`!(rc:int32) (wc:int32) k.
     val rc + k <= val wc ==> val(word_add rc (word k)) = val rc + k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HVCK_VAL_ADD THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  UNDISCH_TAC `val(rc:int32) + k <= val(wc:int32)` THEN ARITH_TAC);;

let s2n_hvck_rd_args u rct wt =
  [`extension:int64`; u; `bdata:int64`; `bsize:int32`; rct; `wc:int32`; wt;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_hvck_rd u rct wt =
  s2n_hvck_sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (s2n_hvck_rd_args u rct wt);;

let s2n_hvck_rd_any u rct =
  s2n_hvck_rd u rct (subst [rct,`rr:int32`]
    `read (memory :> bytes16(word_add bdata (word(val(rr:int32))))) s`);;

let s2n_hvck_u1 = `word_add stackpointer (word 3420):int64`
and s2n_hvck_u2 = `word_add stackpointer (word 3422):int64`;;

let S2N_HVCK_TO_HEAD_TAC =
  S2N_HVCK_HEAD_TAC THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC s2n_hvck_ex (20--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ARM_STEPS_TAC s2n_hvck_ex [28] THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC s2n_hvck_ex (29--37);;

let S2N_HVCK_SP_FACTS_TAC offs =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral k]
      S2N_HVCK_SP_NONZERO) THEN
    ANTS_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC])
  offs;;

let S2N_HVCK_HEAD0_TAC pre =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HVCK_LEN16_TAC THEN
  pre THEN
  ARM_STEPS_TAC s2n_hvck_ex (1--12) THEN s2n_hvck_ru16_1 13 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
  ARM_STEPS_TAC s2n_hvck_ex (14--18) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64;
    MP (SPEC `n:num` S2N_HVCK_ZX16) (ASSUME `n < 65536`)]) THEN
  ARM_STEPS_TAC s2n_hvck_ex [19] THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC s2n_hvck_ex (20--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ARM_STEPS_TAC s2n_hvck_ex [28] THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC s2n_hvck_ex (29--37);;

let S2N_HVCK_REST_FACTS_TAC es sname bounds =
  let s = mk_var(sname,`:armstate`) in
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `l:byte list` &&
                           free_in s (concl th)
    then MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`;
                       `l:byte list`; es; `t:byte list`; s]
                      S2N_HVCK_REST_MEM)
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

let S2N_HVCK_ENTRY_MEM_AT = prove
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
                `s:armstate`] S2N_HVCK_ENTRY_MEM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD_ASSOC]);;

let S2N_HVCK_BYTES24_FIELDS = prove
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

let S2N_HVCK_NOCARRY_N = prove
 (`!n. n < 2 EXP 32
       ==> !x:int32. (&(val x) - &n:int = &(val(word_sub x (word n)))) <=>
                     n <= val x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int32`; `word n:int32`] NOCARRY_WORD_SUB) THEN
  SUBGOAL_THEN `val(word n:int32) = n` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_HVCK_ADD_NONZERO = prove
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

let S2N_HVCK_WREG_TAC sname reg v =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                       [reg; s]), v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
    ALL_TAC];;

let s2n_hvck_rraw_tac cur len = s2n_hvck_sim
  S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`extension:int64`; mk_comb(`word:num->int32`,len); `bdata:int64`;
   mk_binop `word_add:int32->int32->int32` cur `word 4:int32`; `wc:int32`;
   `read (memory :> bytes8(word_add extension (word 36))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let s2n_hvck_binit_tac cur len = s2n_hvck_sim
  S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`word_add stackpointer (word 3432):int64`;
   subst [cur,`cur:int32`] `word_add bdata (word(val(cur:int32) + 4)):int64`;
   mk_comb(`word:num->int32`,len);
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let s2n_hvck_sinit_tac = s2n_hvck_sim
  S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`word_add stackpointer (word 3456):int64`;
   `word_add stackpointer (word 3432):int64`; `V24:num`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let s2n_hvck_sskip_tac len k =
  ASSUME_TAC(SPEC len LE_0) THEN
  ASSUME_TAC(SPEC len (ARITH_RULE `!n. ~(n < 0 + n)`)) THEN
  s2n_hvck_sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`word_add stackpointer (word 3456):int64`; mk_comb(`word:num->int32`,len);
   mk_comb(`word:num->int32`,len); `word 0:int32`; `word 0:int32`;
   `read (memory :> bytes8(word_add stackpointer (word 3492))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`] k;;

let s2n_hvck_eccp_tac = s2n_hvck_sim
  S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `word_add stackpointer (word 3424):int64`; `config:int64`;
   `override:int64`; `cpolicy:int64`; `ep:int64`; `pc:num`; `read X30 s`;
   `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

(* The 24 bytes of the blob of the share as the value V24, with its two     *)
(* fields as pure facts                                                     *)
let S2N_HVCK_V24_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  ABBREV_TAC (mk_eq(`V24:num`,
    list_mk_comb(`read:(armstate,num)component->armstate->num`,
      [`memory :> bytes(word_add stackpointer (word 3432),24)`; s]))) THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     rhs(concl th) = `V24:num`) asl) in
    let fth = CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                        DEPTH_CONV NUM_ADD_CONV)
               (MATCH_MP S2N_HVCK_BYTES24_FIELDS th) in
    let l1 = lhs(concl(CONJUNCT1 fth)) and l2 = lhs(concl(CONJUNCT2 fth)) in
    let k1 = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l1)
                      asl)
    and k2 = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l2)
                      asl) in
    ASSUME_TAC(TRANS (SYM(CONJUNCT1 fth)) k1) THEN
    ASSUME_TAC(TRANS (SYM(CONJUNCT2 fth)) k2));;

let S2N_HVCK_V24_AFTER_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let lt = mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
      `memory :> bytes(word_add stackpointer (word 3456),24)`), s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
      rand(concl th) = `V24:num` && lhand(concl th) = lt) asl) in
    let fth = CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                        DEPTH_CONV NUM_ADD_CONV)
               (MATCH_MP S2N_HVCK_BYTES24_FIELDS th) in
    let p1 = snd(find (fun (_,th) -> is_eq(concl th) &&
               lhs(concl th) = rand(concl(CONJUNCT1 fth))) asl)
    and p2 = snd(find (fun (_,th) -> is_eq(concl th) &&
               lhs(concl th) = rand(concl(CONJUNCT2 fth))) asl) in
    ASSUME_TAC(TRANS (CONJUNCT1 fth) p1) THEN
    ASSUME_TAC(TRANS (CONJUNCT2 fth) p2));;

let S2N_HVCK_PC2_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC ths THEN ASM_REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_HVCK_S1_TAC b cur g kk =
  let len = mk_comb(`LENGTH:byte list->num`,kk) in
  let wl16 = mk_comb(`word:num->int16`,len)
  and wl32 = mk_comb(`word:num->int32`,len) in
  let cur2 = mk_binop `word_add:int32->int32->int32` cur `word 2:int32` in
  let st k = "s"^string_of_int k in
  let zx16all = MP (SPEC len S2N_HVCK_ZX16)
               (ASSUME(mk_binop `(<):num->num->bool` len `65536`)) in
  let zx16 = let c = CONJUNCTS zx16all in
             end_itlist CONJ [el 0 c; el 1 c; el 2 c] in
  let nocarry = MP (SPEC len S2N_HVCK_NOCARRY_N)
    (MP (ARITH_RULE(mk_imp(mk_binop `(<):num->num->bool` len `65536`,
                           mk_binop `(<):num->num->bool` len `2 EXP 32`)))
        (ASSUME(mk_binop `(<):num->num->bool` len `65536`))) in
  ARM_STEPS_TAC s2n_hvck_ex ((b+1)--(b+3)) THEN
  s2n_hvck_rd s2n_hvck_u1 cur
    (mk_comb(`word_bytereverse:int16->int16`,g)) (b+4) THEN
  ARM_STEPS_TAC s2n_hvck_ex ((b+5)--(b+8)) THEN
  s2n_hvck_rd s2n_hvck_u2 cur2
    (mk_comb(`word_bytereverse:int16->int16`,wl16)) (b+9) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
  ARM_STEPS_TAC s2n_hvck_ex ((b+10)--(b+14)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; zx16]) THEN
  ARM_STEPS_TAC s2n_hvck_ex [b+15] THEN
  S2N_HVCK_PC2_TAC[nocarry; NOCARRY_WORD_SUB; zx16] THEN
  ARM_STEPS_TAC s2n_hvck_ex ((b+16)--(b+17)) THEN
  S2N_HVCK_WREG_TAC (st(b+17)) `W1` wl32 THEN
  s2n_hvck_rraw_tac cur len (b+18) THEN
  ARM_STEPS_TAC s2n_hvck_ex ((b+19)--(b+23)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; zx16]) THEN
  S2N_HVCK_WREG_TAC (st(b+23)) `W2` wl32 THEN
  s2n_hvck_binit_tac cur len (b+24) THEN
  ARM_STEPS_TAC s2n_hvck_ex ((b+25)--(b+29)) THEN
  S2N_HVCK_V24_TAC (st(b+29)) THEN
  s2n_hvck_sinit_tac (b+30) THEN
  S2N_HVCK_V24_AFTER_TAC THEN
  ARM_STEPS_TAC s2n_hvck_ex ((b+31)--(b+34)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; zx16]) THEN
  S2N_HVCK_WREG_TAC (st(b+34)) `W1` wl32 THEN
  s2n_hvck_sskip_tac len (b+35) THEN
  ARM_STEPS_TAC s2n_hvck_ex ((b+36)--(b+44)) THEN
  s2n_hvck_eccp_tac (b+45);;

let S2N_HVCK_ENTRY_FACTS_TAC sname i cur =
  let s = mk_var(sname,`:armstate`) in
  let kk = subst [i,`i:num`] `SND(EL i (es:(int16#byte list)list))` in
  let len = mk_comb(`LENGTH:byte list->num`,kk) in
  let fits = subst [cur,`cur:int32`; len,`len:num`]
               `val(cur:int32) + 4 + len <= val(wc:int32)` in
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `l:byte list` &&
                           free_in s (concl th)
    then MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`; `l:byte list`;
                       `es:(int16#byte list)list`; `t:byte list`; i; s;
                       mk_comb(`val:int32->num`,cur)] S2N_HVCK_ENTRY_MEM_AT)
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
   [CONJ_TAC THEN MATCH_MP_TAC S2N_HVCK_VAL_ADD THEN
    MAP_EVERY UNDISCH_TAC [fits; `val(wc:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [cur,`cur:int32`; len,`len:num`]
   `len <= val(word_sub wc (word_add (cur:int32) (word 4)))`)
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`wc:int32`;
                  mk_binop `word_add:int32->int32->int32` cur `word 4:int32`]
      S2N_HVCK_VAL_SUB) THEN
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
    MATCH_MP_TAC S2N_HVCK_ADD_NONZERO THEN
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

let S2N_HVCK_MP_COND_TAC hyp =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = hyp
    then STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (MP th (ASSUME hyp)))
    else failwith "S2N_HVCK_MP_COND_TAC");;



(* ------------------------------------------------------------------------- *)
(* Subregions of separated regions, and the predicate of the tables of the   *)
(* preferences (pointers, codes, curves, KEMs and their fields).             *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_NONOVERLAPPING_SUB = prove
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

let S2N_HVCK_NONOVERLAPPING_SUB0 = prove
 (`!(a:int64) n m (b:int64) l.
     nonoverlapping (a,n) (b,l) /\ m <= n ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`; `m:num`; `b:int64`; `l:num`]
    S2N_HVCK_NONOVERLAPPING_SUB) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0]);;

let S2N_HVCK_NONOVERLAPPING_SUB2 = prove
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
    MATCH_MP_TAC S2N_HVCK_NONOVERLAPPING_SUB THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`k0 <= k`; `k + m <= k0 + n`] THEN ARITH_TAC]);;

let S2N_HVCK_SUBREGION_TAC =
  let num_tac = CONV_TAC NUM_REDUCE_CONV THEN NO_TAC in
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_HVCK_NONOVERLAPPING_SUB2 th) THEN num_tac)
  ORELSE
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ]
      S2N_HVCK_NONOVERLAPPING_SUB) th) THEN num_tac) ORELSE
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ]
      S2N_HVCK_NONOVERLAPPING_SUB0) th) THEN num_tac);;

let S2N_HVCK_ALL_SUB = prove
 (`!(L:(int64#num)list) (a:int64) n k m.
     ALL (nonoverlapping (a,n)) L /\ k + m <= n
     ==> ALL (nonoverlapping (word_add a (word k),m)) L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (nonoverlapping (a:int64,n)) (L:(int64#num)list)` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HVCK_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

let S2N_HVCK_ALL_SUB0 = prove
 (`!(L:(int64#num)list) (a:int64) n m.
     ALL (nonoverlapping (a,n)) L /\ m <= n ==> ALL (nonoverlapping (a,m)) L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:(int64#num)list`; `a:int64`; `n:num`; `0`; `m:num`]
    S2N_HVCK_ALL_SUB) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0]);;

let S2N_HVCK_ALL_SUB2 = prove
 (`!(L:(int64#num)list) (a:int64) k0 n.
     ALL (nonoverlapping (word_add a (word k0),n)) L
     ==> !k m. k0 <= k /\ k + m <= k0 + n
               ==> ALL (nonoverlapping (word_add a (word k),m)) L`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (a:int64) (word k) =
                word_add (word_add a (word k0)) (word(k - k0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `k0 <= k` THEN ARITH_TAC;
    MATCH_MP_TAC S2N_HVCK_ALL_SUB THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`k0 <= k`; `k + m <= k0 + n`] THEN ARITH_TAC]);;

let S2N_HVCK_ALL_SUBREGION_TAC =
  let num_tac = CONV_TAC NUM_REDUCE_CONV THEN NO_TAC in
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_HVCK_ALL_SUB2 th) THEN num_tac)
  ORELSE
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] S2N_HVCK_ALL_SUB) th)
    THEN num_tac) ORELSE
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] S2N_HVCK_ALL_SUB0) th)
    THEN num_tac);;

let s2n_hvck_tables = new_definition
 `s2n_hvck_tables nc (carr:int64) (cp:num->int64) (cid:num->int16)
     (cnid:num->int32) (csz:num->byte) nk (garr:int64) (kg:num->int64)
     (kid:num->int16) (kcv:num->int64) (kkm:num->int64) (knid:num->int32)
     (kfirst:num->byte) (kcnid:num->int32) (kcs:num->byte) (kpk:num->int16)
     (s:armstate) <=>
    (!j. j < nc
         ==> read (memory :> bytes64(word_add carr (word(8 * j)))) s = cp j /\
             read (memory :> bytes16(cp j)) s = cid j /\
             read (memory :> bytes32(word_add (cp j) (word 4))) s = cnid j /\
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
                  read (memory :> bytes32(word_add (kcv j) (word 4))) s =
                  kcnid j /\
                  read (memory :> bytes8(word_add (kcv j) (word 16))) s =
                  kcs j))`;;

(* The state of the allocator and the caller's blocks, kept by the frames   *)
(* that write no memory of the allocator                                    *)
let s2n_hvck_hkeep = new_definition
 `s2n_hvck_hkeep (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
     (h:H) (bl:(int64#num)list) (cont:int64#num->num) (s:armstate) <=>
    heap_repr h s /\
    ALL (\blk. read (memory :> bytes blk) s = cont blk) bl /\
    (!x. MEM x bl ==> MEM x (live h))`;;

let S2N_HVCK_READ_KEEP = prove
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

let S2N_HVCK_HKEEP_FRAME = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free
    (L:(int64#num)list) h bl cont s s'.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\r. ALL (nonoverlapping r) regions) L /\
     (!a n. ALL (nonoverlapping (a,n)) L
            ==> read (memory :> bytes(a,n)) s' =
                read (memory :> bytes(a,n)) s) /\
     s2n_hvck_hkeep heap_repr live h bl cont s
     ==> s2n_hvck_hkeep heap_repr live h bl cont s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hvck_hkeep] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:int64#num. EX (contained x) regions ==> ALL (nonoverlapping x) L`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ALL (\r. ALL (nonoverlapping r) regions) (L:(int64#num)list)` THEN
    MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[allocator_model]) THEN
    DISCH_THEN(MATCH_MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL S2N_HVCK_READ_KEEP))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`;
                   `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                   `free:H->int64->H`; `h:H`; `s:armstate`]
      ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
          bl` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int64`; `n:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
      [SYM(MATCH_MP th (ASSUME `MEM (p:int64,n:num) bl`))]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The tables are kept by a change of the state that keeps the memory apart *)
(* from the regions L                                                        *)
let S2N_HVCK_TABLES_KEEP = prove
 (`!nc carr cp cid cnid csz nk garr kg kid kcv kkm knid kfirst kcnid kcs kpk
    (L:(int64#num)list) s s'.
     (!a n. ALL (nonoverlapping (a,n)) L
            ==> read (memory :> bytes(a,n)) s' =
                read (memory :> bytes(a,n)) s) /\
     (!j. j < nc
          ==> ALL (nonoverlapping (word_add carr (word(8 * j)),8)) L /\
              ALL (nonoverlapping (cp j,32)) L) /\
     (!j. j < nk
          ==> ALL (nonoverlapping (word_add garr (word(8 * j)),8)) L /\
              ALL (nonoverlapping (kg j,40)) L /\
              (~(kcv j = word 0) /\ ~(kkm j = word 0)
               ==> ALL (nonoverlapping (word_add (kkm j) (word 8),8)) L /\
                   ALL (nonoverlapping (kcv j,32)) L)) /\
     s2n_hvck_tables nc carr cp cid cnid csz nk garr kg kid kcv kkm knid
       kfirst kcnid kcs kpk s
     ==> s2n_hvck_tables nc carr cp cid cnid csz nk garr kg kid kcv kkm
           knid kfirst kcnid kcs kpk s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hvck_tables] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "keep")
   (CONJUNCTS_THEN2 (LABEL_TAC "nj")
     (CONJUNCTS_THEN2 (LABEL_TAC "nk") (CONJUNCTS_THEN2
       (LABEL_TAC "tj") (LABEL_TAC "tk"))))) THEN
  let keep_tac =
    MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL S2N_HVCK_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 1 (CONJUNCTS(SPEC_ALL S2N_HVCK_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL S2N_HVCK_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL S2N_HVCK_READ_KEEP))) in
  let rd_tac =
    W(fun (asl,w) ->
      let l = lhs w in
      SUBGOAL_THEN (mk_eq(l,vsubst [`s:armstate`,`s':armstate`] l))
       SUBST1_TAC THENL
       [keep_tac THEN USE_THEN "keep" MATCH_MP_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE S2N_HVCK_ALL_SUBREGION_TAC);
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
(* Keeping the tables and the allocator through the frame (after             *)
(* s2n_client_supported_groups_recv_proof.ml). The frame c0 of the goal      *)
(* without the allocator's regions writes the connection, the stack, the TLS *)
(* block, the stuffer and AWS-LC's region, and so keeps the state of the     *)
(* allocator (by the frame axiom of allocator_model); the full frame keeps   *)
(* the tables, which are apart from the allocator's regions too.             *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_SEQ_KEEPS = prove
 (`!(r1:armstate->armstate->bool) r2 (c:(armstate,V)component).
     (!s s'. r1 s s' ==> read c s' = read c s) /\
     (!s s'. r2 s s' ==> read c s' = read c s)
     ==> !s s'. (r1 ,, r2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_HVCK_MAYCHANGE_KEEP_TAC : tactic =
  fun (asl,w) ->
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th ->
      match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    if is_list cs then
      let pth = ISPECL [c; cs; s; s']
                  MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
      let allg = lhand(lhand(concl pth)) in
      let allth = TAC_PROOF((asl,allg),
        REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        ORTHOGONAL_COMPONENTS_TAC) in
      ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w)
    else
      (MATCH_MP_TAC(el 1 (CONJUNCTS MAYCHANGE_REGIONS_PRESERVES)) THEN
       EXISTS_TAC(rand cs) THEN ASM_REWRITE_TAC[]) (asl,w);;

let rec S2N_HVCK_KEEPS_TAC g =
  ((MATCH_MP_TAC S2N_HVCK_SEQ_KEEPS THEN CONJ_TAC THEN
    S2N_HVCK_KEEPS_TAC) ORELSE
   (REPEAT GEN_TAC THEN DISCH_TAC THEN S2N_HVCK_MAYCHANGE_KEEP_TAC)) g;;

let s2n_hvck_five =
  `[conn:int64,4280; stackpointer:int64,3600; tlsb:int64,36;
    extension:int64,40; ka:int64,kl:num]`;;

let s2n_hvck_all_regions =
  mk_binop `APPEND:(int64#num)list->(int64#num)list->(int64#num)list`
    s2n_hvck_five `regions:(int64#num)list`;;

(* The frame c keeps the memory apart from the regions L ("frame" or        *)
(* "frame0", L the five regions and the allocator's, or the five)           *)
let S2N_HVCK_FRAME_TAC lab c lt =
  let tm = list_mk_forall([`s:armstate`; `s':armstate`],
    mk_imp(list_mk_comb(c,[`s:armstate`; `s':armstate`]),
     subst [lt,`L:(int64#num)list`]
      `!a n. ALL (nonoverlapping (a,n)) (L:(int64#num)list)
             ==> read (memory :> bytes(a,n)) s' =
                 read (memory :> bytes(a,n)) s`)) in
  SUBGOAL_THEN tm (LABEL_TAC lab) THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL; ALL_APPEND] THEN STRIP_TAC THEN
    UNDISCH_TAC (list_mk_comb(c,[`s:armstate`; `s':armstate`])) THEN
    SPEC_TAC(`s':armstate`,`s':armstate`) THEN
    SPEC_TAC(`s:armstate`,`s:armstate`) THEN
    S2N_HVCK_KEEPS_TAC;
    ALL_TAC];;

let S2N_HVCK_ENSURES_KEEP = prove
 (`!(P:armstate->bool) Q Q' C J.
     (!s s'. J s /\ C s s' ==> J s') /\ (!s. P s ==> J s) /\
     (!s. Q' s /\ J s ==> Q s) /\ ensures arm P Q' C
     ==> ensures arm P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:armstate`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  ASM_MESON_TAC[]);;

let S2N_HVCK_WHILE = prove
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

let s2n_hvck_is_tables t =
  try fst(dest_const(fst(strip_comb t))) = "s2n_hvck_tables"
  with Failure _ -> false;;

let s2n_hvck_is_hkeep t =
  try fst(dest_const(fst(strip_comb t))) = "s2n_hvck_hkeep"
  with Failure _ -> false;;

let s2n_hvck_is_kept t = s2n_hvck_is_tables t || s2n_hvck_is_hkeep t;;

(* KEEP_TAC removes the conjuncts of the tables and of the allocator from   *)
(* the postcondition of the goal, which the frame keeps (lab: "keepJ" for   *)
(* the frame c0, with both, "keepT" for the full frame, with the tables)    *)
(* An implication whose conclusion's conjuncts are among (or follow by     *)
(* rewriting from) the antecedent's (whose existentials and disjunctions   *)
(* are kept as they are)                                                   *)
let S2N_HVCK_IMP_ACCEPT_TAC =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(REWRITE_TAC[s2n_hvck_tables] THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN NO_TAC;;

let S2N_HVCK_KEEP_GEN_TAC lab =
  W(fun (asl,w) ->
    let ensc,c = dest_comb w in
    let ensp,q = dest_comb ensc in
    let sv,body = dest_abs q in
    let cs = conjuncts body in
    let jts = filter s2n_hvck_is_tables cs @
              filter s2n_hvck_is_hkeep cs in
    let cs' = filter (not o s2n_hvck_is_kept) cs in
    let q' = mk_abs(sv,list_mk_conj cs') in
    let jl = mk_abs(sv,list_mk_conj jts) in
    MATCH_MP_TAC S2N_HVCK_ENSURES_KEEP THEN
    EXISTS_TAC q' THEN EXISTS_TAC jl THEN
    REPEAT CONJ_TAC THENL
     [BETA_TAC THEN USE_THEN lab MATCH_ACCEPT_TAC;
      GEN_TAC THEN BETA_TAC THEN S2N_HVCK_IMP_ACCEPT_TAC;
      GEN_TAC THEN BETA_TAC THEN S2N_HVCK_IMP_ACCEPT_TAC;
      ALL_TAC]);;

let S2N_HVCK_KEEP_TAC = S2N_HVCK_KEEP_GEN_TAC "keepJ";;

let S2N_HVCK_KEEPT_TAC = S2N_HVCK_KEEP_GEN_TAC "keepT";;

let s2n_hvck_tables_args =
  [`nc:num`; `carr:int64`; `cp:num->int64`; `cid:num->int16`;
   `cnid:num->int32`; `csz:num->byte`; `nk:num`; `garr:int64`;
   `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`; `kkm:num->int64`;
   `knid:num->int32`; `kfirst:num->byte`; `kcnid:num->int32`;
   `kcs:num->byte`; `kpk:num->int16`];;

(* The facts nj and nk of the separation of the tables from the regions L   *)
(* (lt), from the hypotheses of the statement                               *)
let S2N_HVCK_NJK_TAC labj labk lt =
  let nj = subst [lt,`L:(int64#num)list`]
            `!j. j < nc
                 ==> ALL (nonoverlapping (word_add carr (word(8 * j)),8))
                         (L:(int64#num)list) /\
                     ALL (nonoverlapping ((cp:num->int64) j,32)) L`
  and nk = subst [lt,`L:(int64#num)list`]
            `!j. j < nk
                 ==> ALL (nonoverlapping (word_add garr (word(8 * j)),8))
                         (L:(int64#num)list) /\
                     ALL (nonoverlapping ((kg:num->int64) j,40)) L /\
                     (~((kcv:num->int64) j = word 0) /\
                      ~((kkm:num->int64) j = word 0)
                      ==> ALL (nonoverlapping (word_add (kkm j) (word 8),8))
                              L /\
                          ALL (nonoverlapping (kcv j,32)) L)` in
  let inst_tac free_tm hyp =
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) && free_in free_tm (concl th) &&
         not(free_in `read:(armstate,int64)component->armstate->int64`
               (concl th)) &&
         free_in `regions:(int64#num)list` (concl th)
      then MP_TAC(MP (SPEC `j:num` th) (ASSUME hyp))
      else failwith "") THEN
    REWRITE_TAC[s2n_ks_recv_apart_gcc13_O2; ALL; ALL_APPEND] THEN
    DISCH_THEN(fun th -> SIMP_TAC[th]) in
  SUBGOAL_THEN nj (LABEL_TAC labj) THENL
   [REWRITE_TAC[ALL; ALL_APPEND] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    inst_tac `carr:int64` `j < nc`;
    ALL_TAC] THEN
  SUBGOAL_THEN nk (LABEL_TAC labk) THENL
   [REWRITE_TAC[ALL; ALL_APPEND] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    inst_tac `garr:int64` `j < nk`;
    ALL_TAC];;

(* keepJ (for c0, the tables and the allocator) and keepT (for c, the       *)
(* tables), from "frame0" and "frame" and the separation facts nj0, nk0 (of  *)
(* the five regions) and nj, nk (and the allocator's)                        *)
let S2N_HVCK_KEEPJ_TAC c0 c =
  let jt s = list_mk_comb(`s2n_hvck_tables`,s2n_hvck_tables_args @ [s])
  and ht h s = list_mk_comb(`s2n_hvck_hkeep:(H->armstate->bool)->
                               (H->(int64#num)list)->H->(int64#num)list->
                               (int64#num->num)->armstate->bool`,
                [`heap_repr:H->armstate->bool`; `live:H->(int64#num)list`; h;
                 `bl:(int64#num)list`; `cont:int64#num->num`; s]) in
  let hv = `hh:H` and sv = `s:armstate` and sv' = `s':armstate` in
  let tmj = list_mk_forall([hv; sv; sv'],
    mk_imp(mk_conj(mk_conj(jt sv,ht hv sv),list_mk_comb(c0,[sv; sv'])),
           mk_conj(jt sv',ht hv sv')))
  and tmt = list_mk_forall([sv; sv'],
    mk_imp(mk_conj(jt sv,list_mk_comb(c,[sv; sv'])),jt sv')) in
  let tkeep lt lab_frame labj labk =
    MATCH_MP_TAC(ISPECL (s2n_hvck_tables_args @ [lt; sv; sv'])
      S2N_HVCK_TABLES_KEEP) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN lab_frame MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN labj ACCEPT_TAC; USE_THEN labk ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC] in
  SUBGOAL_THEN
   (mk_comb(`ALL (\r. ALL (nonoverlapping r) (regions:(int64#num)list))`,
            s2n_hvck_five)) ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      match concl th with
        Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),Var("regions",_)) -> true
      | _ -> false))) THEN
    REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN tmj (LABEL_TAC "keepJ") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [tkeep s2n_hvck_five "frame0" "nj0" "nk0";
      MATCH_MP_TAC(ISPECL
       [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; s2n_hvck_five;
        hv; `bl:(int64#num)list`; `cont:int64#num->num`; sv; sv']
       S2N_HVCK_HKEEP_FRAME) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "frame0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN tmt (LABEL_TAC "keepT") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    tkeep s2n_hvck_all_regions "frame" "nj" "nk";
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* AWS-LC's region through the calls: the invariant s2n_ks_recv_kex_gcc13_O2 *)
(* at the start, after calls that change no object, after the replacement   *)
(* of the client's ECC key (NEWCE) or KEM group key (NEWKCE), and a key     *)
(* made and freed again (FRAME_FREED).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_KEX_INIT = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m ce0 kce0.
     (ce0 = word 0 \/ ?v. kv m ce0 = SOME(Kex_pkey v)) /\
     (kce0 = word 0 \/ ?v. kv m kce0 = SOME(Kex_pkey v)) /\
     (~(ce0 = word 0) /\ ~(kce0 = word 0) ==> ~(ce0 = kce0))
     ==> s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 m ce0 kce0`,
  REWRITE_TAC[s2n_ks_recv_kex_gcc13_O2] THEN MESON_TAC[]);;

(* AWS-LC's region changed by calls that leave no object changed *)
let S2N_HVCK_KEX_FRAME0 = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m ce0 kce0 mm mm' ce kce.
     s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 mm ce kce /\
     evp_kex_frame kv ko mm (word 0) mm'
     ==> s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 mm' ce kce`,
  REWRITE_TAC[s2n_ks_recv_kex_gcc13_O2; evp_kex_frame] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[]);;

(* The client's ECC key ce replaced by a new key pk: the parse that made pk *)
(* (from mm to m1) and the free of ce (from m1 to m2)                       *)
let S2N_HVCK_KEX_NEWCE = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m ce0 kce0 mm ce kce pk m1
    m2 w.
     s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 mm ce kce /\
     ~(pk = word 0) /\ kv mm pk = NONE /\ kv m1 pk = SOME(Kex_pkey w) /\
     evp_kex_frame kv ko mm pk m1 /\ evp_kex_frame kv ko m1 ce m2 /\
     (~(ce = word 0) ==> kv m2 ce = NONE) /\ (ce = word 0 ==> m2 = m1)
     ==> s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 m2 pk kce`,
  REWRITE_TAC[s2n_ks_recv_kex_gcc13_O2; evp_kex_frame] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(pk:int64 = ce) /\ ~(pk:int64 = kce)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[option_DISTINCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ~(q:int64 = word 0) /\ ~(q = ce)
        ==> (kv:num->int64->kex_obj option) (m2:num) q = kv m1 q`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `ce:int64 = word 0` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(ko:num->K) m2 = ko m1` ASSUME_TAC THENL
   [ASM_CASES_TAC `ce:int64 = word 0` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[option_DISTINCT];
    ASM_MESON_TAC[];
    X_GEN_TAC `q:int64` THEN STRIP_TAC THEN
    ASM_CASES_TAC `q:int64 = ce` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;

(* A key that a call leaves an object of AWS-LC *)
let S2N_HVCK_KEY_KEPT = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) mm m1 p c.
     (c = word 0 \/ ?w. kv mm c = SOME(Kex_pkey w)) /\
     (~(p = word 0) ==> kv mm p = NONE) /\ evp_kex_frame kv ko mm p m1
     ==> (c = word 0 \/ ?w. kv m1 c = SOME(Kex_pkey w))`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[option_DISTINCT]);;

(* The client's KEM group key kce replaced by pk (NULL for the curve none)  *)
let S2N_HVCK_KEX_NEWKCE = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m ce0 kce0 mm ce kce pk m1
    m2.
     s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 mm ce kce /\
     (~(pk = word 0) ==> kv mm pk = NONE /\ ?w. kv m1 pk = SOME(Kex_pkey w)) /\
     evp_kex_frame kv ko mm pk m1 /\ evp_kex_frame kv ko m1 kce m2 /\
     (~(kce = word 0) ==> kv m2 kce = NONE) /\ (kce = word 0 ==> m2 = m1)
     ==> s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 m2 ce pk`,
  REWRITE_TAC[s2n_ks_recv_kex_gcc13_O2; evp_kex_frame] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(pk = word 0) ==> ~(pk:int64 = ce) /\ ~(pk:int64 = kce)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_MESON_TAC[option_DISTINCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ~(q:int64 = word 0) /\ ~(q = kce)
        ==> (kv:num->int64->kex_obj option) (m2:num) q = kv m1 q`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `kce:int64 = word 0` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(ko:num->K) m2 = ko m1` ASSUME_TAC THENL
   [ASM_CASES_TAC `kce:int64 = word 0` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. ~(q:int64 = word 0) /\ ~(q = pk)
        ==> (kv:num->int64->kex_obj option) (m1:num) q = kv mm q`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_CASES_TAC `pk:int64 = word 0` THEN ASM_MESON_TAC[];
    ASM_CASES_TAC `pk:int64 = word 0` THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_CASES_TAC `pk:int64 = word 0` THEN ASM_MESON_TAC[option_DISTINCT];
    X_GEN_TAC `q:int64` THEN STRIP_TAC THEN
    ASM_CASES_TAC `q:int64 = kce` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;

(* A key pk that a call made from mm to m1 and that a later call freed (to  *)
(* m2): no object has changed                                               *)
let S2N_HVCK_FRAME_FREED = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) mm m1 m2 pk.
     evp_kex_frame kv ko mm pk m1 /\ evp_kex_frame kv ko m1 pk m2 /\
     (~(pk = word 0) ==> kv mm pk = NONE /\ kv m2 pk = NONE) /\
     (pk = word 0 ==> m2 = m1)
     ==> evp_kex_frame kv ko mm (word 0) m2`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value of the client's key. For a connection that enters with no       *)
(* client share (the curve cc0 and the key ce0 are NULL): the curve cc kept  *)
(* so far is NULL and then so is the key ce, or cc is the curve cp j of the  *)
(* server's preferences for an entry (cid j,k) among the entries ents read   *)
(* so far, and the key ce is the object of AWS-LC's region mm that is the    *)
(* public key of the group val(cnid j) for the point k (the value that the   *)
(* parse of the share gives). The lemmas are those of s2n_ks_recv_kex above: *)
(* the initial state, more entries, a call that leaves the key a live object *)
(* (FRAME), a new key made by a parse and the free of the old one (NEWCE).   *)
(* CLAUSE is the conjunct of the statement for the state at the end.         *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_key = new_definition
 `s2n_hvck_key (kv:num->int64->kex_obj option)
    (pt:num->byte list->byte list) (nc:num) (cp:num->int64)
    (cid:num->int16) (cnid:num->int32) (cc0:int64) (ce0:int64)
    (ents:(int16#byte list)list) (cc:int64) (mm:num) (ce:int64) <=>
    (cc0 = word 0 /\ ce0 = word 0
     ==> (cc = word 0 ==> ce = word 0) /\
         (~(cc = word 0)
          ==> ~(ce = word 0) /\
              ?j k. j < nc /\ cc = cp j /\ MEM (cid j,k) ents /\
                    kv mm ce =
                    SOME(Kex_pkey(Evp_pkey_public (val(cnid j))
                                   (pt (val(cnid j)) k)))))`;;

let S2N_HVCK_INIT = prove
 (`!(kv:num->int64->kex_obj option) (pt:num->byte list->byte list) (nc:num)
    (cp:num->int64) (cid:num->int16) (cnid:num->int32) (cc0:int64)
    (ce0:int64) (mm:num).
     s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 [] cc0 mm ce0`,
  REWRITE_TAC[s2n_hvck_key] THEN MESON_TAC[]);;

let S2N_HVCK_MONO = prove
 (`!(kv:num->int64->kex_obj option) (pt:num->byte list->byte list) (nc:num)
    (cp:num->int64) (cid:num->int16) (cnid:num->int32) (cc0:int64)
    (ce0:int64) (ents:(int16#byte list)list) (ents':(int16#byte list)list)
    (cc:int64) (mm:num) (ce:int64).
     (!x. MEM x ents ==> MEM x ents') /\
     s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents cc mm ce
     ==> s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents' cc mm ce`,
  REWRITE_TAC[s2n_hvck_key] THEN MESON_TAC[]);;

let S2N_HVCK_FRAME = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K)
    (pt:num->byte list->byte list) (nc:num) (cp:num->int64)
    (cid:num->int16) (cnid:num->int32) (cc0:int64) (ce0:int64)
    (ents:(int16#byte list)list) (cc:int64) (mm:num) (mm':num) (ce:int64)
    (p:int64).
     s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents cc mm ce /\
     evp_kex_frame kv ko mm p mm' /\ (ce = word 0 \/ ~(p = ce))
     ==> s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents cc mm' ce`,
  REWRITE_TAC[s2n_hvck_key; evp_kex_frame] THEN MESON_TAC[]);;

let S2N_HVCK_NEWCE = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K)
    (pt:num->byte list->byte list) (nc:num) (cp:num->int64)
    (cid:num->int16) (cnid:num->int32) (cc0:int64) (ce0:int64)
    (ents:(int16#byte list)list) (mm:num) (ce:int64) (pk:int64) (m1:num)
    (m2:num) (c:int64) (j:num) (k:byte list).
     (ce = word 0 \/ ?v. kv mm ce = SOME(Kex_pkey v)) /\
     ~(pk = word 0) /\ kv mm pk = NONE /\
     kv m1 pk = SOME(Kex_pkey(Evp_pkey_public (val(cnid j))
                               (pt (val(cnid j)) k))) /\
     evp_kex_frame kv ko mm pk m1 /\ evp_kex_frame kv ko m1 ce m2 /\
     (ce = word 0 ==> m2 = m1) /\
     j < nc /\ c = cp j /\ ~(c = word 0) /\ MEM (cid j,k) ents
     ==> s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents c m2 pk`,
  REWRITE_TAC[s2n_hvck_key; evp_kex_frame] THEN MESON_TAC[option_DISTINCT]);;

(* The value of the key is a key (a conjunct of s2n_ks_recv_kex) *)
let S2N_HVCK_KEX_CE = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m ce0 kce0 mm ce kce.
     s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 mm ce kce
     ==> (ce = word 0 \/ ?v. kv mm ce = SOME(Kex_pkey v))`,
  REWRITE_TAC[s2n_ks_recv_kex_gcc13_O2] THEN MESON_TAC[]);;

(* the replacement of the client's KEM group key (after the new key pk was *)
(* made) leaves the value of the client's ECC key                          *)
let S2N_HVCK_NEWKCE = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K)
    (pt:num->byte list->byte list) (nc:num) (cp:num->int64)
    (cid:num->int16) (cnid:num->int32) (cc0:int64) (ce0:int64)
    (ents:(int16#byte list)list) (cc:int64) m ceA kceA (mm:num) (ce:int64)
    (kce:int64) (pk:int64) (m1:num) (m2:num).
     s2n_ks_recv_kex_gcc13_O2 kv ko m ceA kceA mm ce kce /\
     s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents cc mm ce /\
     (~(pk = word 0) ==> kv mm pk = NONE /\ ?w. kv m1 pk = SOME(Kex_pkey w)) /\
     evp_kex_frame kv ko mm pk m1 /\ evp_kex_frame kv ko m1 kce m2 /\
     (~(kce = word 0) ==> kv m2 kce = NONE) /\ (kce = word 0 ==> m2 = m1)
     ==> s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents cc m2 ce`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ce = word 0 \/ ~(pk:int64 = ce)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_ks_recv_kex_gcc13_O2] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "s2n_ks_recv_kex_gcc13_O2"
                       with Failure _ -> false)) THEN
    ASM_MESON_TAC[option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ce = word 0 \/ ~(kce:int64 = ce)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_ks_recv_kex_gcc13_O2] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "s2n_ks_recv_kex_gcc13_O2"
                       with Failure _ -> false)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents cc m1 ce`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_FRAME THEN
    MAP_EVERY EXISTS_TAC [`ko:num->K`; `mm:num`; `pk:int64`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_HVCK_FRAME THEN
  MAP_EVERY EXISTS_TAC [`ko:num->K`; `m1:num`; `kce:int64`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HVCK_CLAUSE = prove
 (`!(kv:num->int64->kex_obj option) (pt:num->byte list->byte list) (nc:num)
    (cp:num->int64) (cid:num->int16) (cnid:num->int32) (cc0:int64)
    (ce0:int64) (ents:(int16#byte list)list) (cc:int64) (mm:num)
    (ce:int64).
     s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 ents cc mm ce
     ==> (cc0 = word 0 /\ ce0 = word 0
          ==> (cc = word 0 ==> ce = word 0) /\
              (~(cc = word 0)
               ==> ~(ce = word 0) /\
                   ?j k. j < nc /\ cc = cp j /\ MEM (cid j,k) ents /\
                         ?m'. mm = m' /\
                              kv m' ce =
                              SOME(Kex_pkey(Evp_pkey_public (val(cnid j))
                                             (pt (val(cnid j)) k)))))`,
  REWRITE_TAC[s2n_hvck_key] THEN MESON_TAC[]);;

let S2N_HVCK_STEP = prove
 (`!(kv:num->int64->kex_obj option) (pt:num->byte list->byte list) (nc:num)
    (cp:num->int64) (cid:num->int16) (cnid:num->int32) (cc0:int64)
    (ce0:int64) (es:(int16#byte list)list) (i:num) (cc:int64) (mm:num)
    (ce:int64).
     i < LENGTH es /\
     s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 (SUB_LIST(0,i) es) cc mm ce
     ==> s2n_hvck_key kv pt nc cp cid cnid cc0 ce0 (SUB_LIST(0,i + 1) es)
          cc mm ce`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HVCK_MONO THEN
  EXISTS_TAC `SUB_LIST(0,i) (es:(int16#byte list)list)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP S2N_HVCK_SUB_LIST_SUC) THEN
  REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]);;

let S2N_HVCK_MEM_ENTRY = prove
 (`!(es:(int16#byte list)list) i (g:int16).
     i < LENGTH es /\ g = FST(EL i es)
     ==> MEM (g,SND(EL i es)) (SUB_LIST(0,i + 1) es)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP S2N_HVCK_SUB_LIST_SUC o
    check (fun th -> concl th = `i < LENGTH(es:(int16#byte list)list)`)) THEN
  ASM_REWRITE_TAC[PAIR; MEM_APPEND; MEM]);;

(* ------------------------------------------------------------------------- *)
(* The predicates of the main loop.                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_q cs =
  parse_term ("\\s. " ^ String.concat " /\\ " cs);;

let s2n_hvck_inv v cs =
  parse_term ("\\" ^ v ^ " s. " ^ String.concat " /\\ " cs);;

let s2n_hvck_wp n inv =
  let v,b = dest_abs inv in
  let sv,bb = dest_abs b in
  mk_abs(v,mk_abs(sv,
    mk_conj(`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`,
            mk_conj(mk_eq(`read PC s`,
                          mk_comb(`word:num->int64`,
                                  mk_binop `(+):num->num->num` `pc:num`
                                    (mk_small_numeral n))),
                    bb))));;

let s2n_hvck_at inv n =
  let v,b = dest_abs inv in vsubst [n,v] b;;

let s2n_hvck_off i =
  "LENGTH(tls_list tls_key_share_entry (SUB_LIST(0," ^ i ^
  ") (es:(int16#byte list)list)))";;

let s2n_hvck_zip i v =
  "s2n_key_share_zip_gcc13_O2 (SUB_LIST(0," ^ i ^
  ") (es:(int16#byte list)list)) " ^ v;;

let s2n_hvck_ccf_v i v =
  "s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc0 (" ^
  s2n_hvck_zip i v ^ ")";;

let s2n_hvck_kst_v i v =
  "s2n_key_share_kem_gcc13_O2 (word (pc + 1017488)) nk kg kav kid kcv kkm " ^
  "kcs kpk kslot (ck0,ckm0,ckc0) (" ^ s2n_hvck_zip i v ^ ")";;

(* The folds over the first i entries with the verdicts vc and vk fixed for *)
(* the iteration, and over the first i + 1 with the verdict bc of the curve *)
(* for the entry i                                                          *)
let s2n_hvck_ccf i = s2n_hvck_ccf_v i "(vc:bool list)";;

let s2n_hvck_kst i = s2n_hvck_kst_v i "(vk:bool list)";;

let s2n_hvck_ccf1 =
  s2n_hvck_ccf_v "(i + 1)" "(APPEND (vc:bool list) [bc])";;

let s2n_hvck_common =
 ["read SP s = word_add stackpointer (word 3296)";
  "read X29 s = word_add stackpointer (word 3296)";
  "read X19 s = conn";
  "read X21 s = extension";
  "read (memory :> bytes64 (word_add stackpointer (word 3296))) s = x29_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3304))) s = " ^
  "returnaddress";
  "read (memory :> bytes64 (word_add stackpointer (word 3312))) s = x19_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3320))) s = x20_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3328))) s = x21_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3336))) s = x22_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3344))) s = x23_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3352))) s = x24_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3360))) s = x25_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3368))) s = x26_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3376))) s = x27_init";
  "read (memory :> bytes64 (word_add stackpointer (word 3384))) s = x28_init";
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
  "read (memory :> bytes64 (word (pc + 1048016))) s = msf";
  "read (memory :> bytes64 (word (pc + 1047304))) s = fm";
  "read (memory :> bytes64 (word (pc + 1047736))) s = ff";
  "read (memory :> bytes64 (word (pc + 1047568))) s = pnf";
  "read (memory :> bytes64 (word (pc + 1046944))) s = stf";
  "read (memory :> bytes64 (word (pc + 1047448))) s = s1f";
  "read (memory :> bytes64 (word (pc + 1047024))) s = cnf";
  "read (memory :> bytes64 (word (pc + 1047184))) s = pif";
  "read (memory :> bytes64 (word (pc + 1047368))) s = scf";
  "read (memory :> bytes64 (word (pc + 1047328))) s = pgf";
  "read (memory :> bytes64 (word (pc + 1046104))) s = cff";
  "read (memory :> bytes64 (word (pc + 1047272))) s = pff";
  "read (memory :> bytes64 (word (pc + 1147128))) s = word (pc + 615568)";
  "read (memory :> bytes64 (word (pc + 1147136))) s = word (pc + 614768)";
  "read (memory :> bytes8 (word (pc + 1221906))) s = word 1";
  "read (memory :> bytes (ea,el)) s = ev"];;

let () = assert
  (layout "got_memset" = 1048016 && layout "got_malloc" = 1047304 &&
   layout "got_free" = 1047736 && layout "got_EVP_PKEY_new" = 1047568 &&
   layout "got_EVP_PKEY_set_type" = 1046944 &&
   layout "got_EVP_PKEY_set1_tls_encodedpoint" = 1047448 &&
   layout "got_EVP_PKEY_CTX_new_id" = 1047024 &&
   layout "got_EVP_PKEY_paramgen_init" = 1047184 &&
   layout "got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid" = 1047368 &&
   layout "got_EVP_PKEY_paramgen" = 1047328 &&
   layout "got_EVP_PKEY_CTX_free" = 1046104 &&
   layout "got_EVP_PKEY_free" = 1047272 &&
   layout "data_s2n_mem_malloc_cb" = 1147128 &&
   layout "data_s2n_mem_free_cb" = 1147136 &&
   layout "data_initialized" = 1221906 &&
   layout "s2n_mem_malloc_no_mlock_impl" = 615568 &&
   layout "s2n_mem_free_no_mlock_impl" = 614768 &&
   layout "got_tls_get_addr" = 1047856 && layout "got_memmove" = 1047848 &&
   layout "data_s2n_ecc_curve_none" = 1017488);;

let s2n_hvck_tables_tm =
  "s2n_hvck_tables nc carr cp cid cnid csz nk garr kg kid kcv kkm knid " ^
  "kfirst kcnid kcs kpk s";;

let s2n_hvck_hkeep_tm h =
  "s2n_hvck_hkeep (heap_repr:H->armstate->bool) " ^
  "(live:H->(int64#num)list) (" ^ h ^ ":H) (bl:(int64#num)list) " ^
  "(cont:int64#num->num) s";;

let s2n_hvck_loop_regs =
 ["read X20 s = word_add conn (word 616)";
  "read X22 s = word_add conn (word 872)";
  "read X26 s = word_add stackpointer (word 3420)";
  "read (memory :> bytes64 (word_add stackpointer (word 3392))) s = " ^
  "word_add stackpointer (word 3422)"];;

let s2n_hvck_kept_cc cc =
  "read (memory :> bytes64 (word_add conn (word 648))) s = " ^ cc;;

let s2n_hvck_kept_k kst =
 ["read (memory :> bytes64 (word_add conn (word 768))) s = FST(" ^ kst ^ ")";
  "read (memory :> bytes64 (word_add conn (word 776))) s = FST(SND(" ^ kst ^
  "))";
  "read (memory :> bytes64 (word_add conn (word 856))) s = SND(SND(" ^ kst ^
  "))"];;

let s2n_hvck_kept i =
  s2n_hvck_kept_cc (s2n_hvck_ccf i) :: s2n_hvck_kept_k
   (s2n_hvck_kst i);;

(* The client's blobs and keys, and AWS-LC's region, for the iteration      *)
let s2n_hvck_res_b =
 ["read (memory :> bytes (word_add conn (word 784),24)) s = (cb1:num)";
  "read (memory :> bytes (word_add conn (word 808),24)) s = (cb2:num)";
  "read (memory :> bytes (word_add conn (word 832),24)) s = (cb3:num)";
  "read (memory :> bytes64 (word_add conn (word 864))) s = (kce:int64)"];;

let s2n_hvck_res =
  ["read (memory :> bytes (ka,kl)) s = (mm:num)";
   "read (memory :> bytes64 (word_add conn (word 656))) s = (ce:int64)"] @
  s2n_hvck_res_b;;

let s2n_hvck_pure_heap h =
  "s2n_ks_recv_heap_gcc13_O2 (live:H->(int64#num)list) (" ^ h ^ ":H) " ^
  "(bl:(int64#num)list) (cb1:num) (cb2:num) (cb3:num)";;

let s2n_hvck_pure_kex mmv cev =
  "s2n_ks_recv_kex_gcc13_O2 (kv:num->int64->kex_obj option) (ko:num->K) " ^
  "(m:num) (ce0:int64) (kce0:int64) (" ^ mmv ^ ":num) (" ^ cev ^
  ":int64) (kce:int64)";;

(* The value of the client's key ce in AWS-LC's region mm: the entries      *)
(* before i1 and the curve cc kept                                          *)
let s2n_hvck_pure_key i1 cc mmv cev =
  "s2n_hvck_key (kv:num->int64->kex_obj option) " ^
  "(pt:num->byte list->byte list) nc cp cid cnid cc0 ce0 " ^
  "(SUB_LIST(0," ^ i1 ^ ") (es:(int16#byte list)list)) (" ^ cc ^ ") (" ^
  mmv ^ ":num) (" ^ cev ^ ":int64)";;

(* The part of the invariant for the entries before i: the verdicts, the    *)
(* state of the allocator and of AWS-LC, the client's blobs and keys         *)
let s2n_hvck_ex_part i =
  "(?(vc:bool list) (vk:bool list) (hh:H) (mm:num) (cb1:num) (cb2:num) " ^
  "(cb3:num) (ce:int64) (kce:int64). LENGTH vc = " ^ i ^ " /\\ " ^
  "LENGTH vk = " ^ i ^ " /\\ " ^
  String.concat " /\\ "
   (s2n_hvck_kept i @ s2n_hvck_res @
    [s2n_hvck_hkeep_tm "hh"; s2n_hvck_pure_heap "hh";
     s2n_hvck_pure_kex "mm" "ce";
     s2n_hvck_pure_key i (s2n_hvck_ccf i) "mm" "ce";
     "s2n_hvck_bk nk cb1 cb2 cb3 kce kb1 kb2 kb3 kce0";
     "s2n_hvck_ver (V:int16->byte list->bool) " ^
     "(es:(int16#byte list)list) (" ^ i ^ ") vc"]) ^ ")";;

let s2n_hvck_cursor i =
  "read (memory :> bytes32 (word_add extension (word 24))) s = " ^
  "word(val (rc:int32) + 2 + " ^ s2n_hvck_off i ^ ")";;

(* At the head of the main loop (0x411f0), before the entry i *)
let s2n_hvck_INV =
  s2n_hvck_inv "i"
   (s2n_hvck_common @ s2n_hvck_loop_regs @
    ["read X23 s = word i"; s2n_hvck_cursor "i"] @
    [s2n_hvck_ex_part "i"; s2n_hvck_tables_tm]);;

let S2N_HVCK_BYTES32_16 = prove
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

let S2N_HVCK_COUNT_STEP = prove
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

let S2N_HVCK_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_HVCK_ZX_ZX_16 = prove
 (`!x:int16. word_zx(word_zx x:int32):int64 = word_zx x`,
  GEN_TAC THEN MATCH_MP_TAC S2N_HVCK_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The predicates of an iteration for the entry i (with cur its cursor).     *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_g i = "FST(EL " ^ i ^ " (es:(int16#byte list)list))";;

let s2n_hvck_k i = "SND(EL " ^ i ^ " (es:(int16#byte list)list))";;

let s2n_hvck_len i = "LENGTH(" ^ s2n_hvck_k i ^ ")";;

(* The share's stuffer at sp + 3456 (its blob at sp + 3432)                 *)
let s2n_hvck_x27 = ["read X27 s = word_zx (" ^ s2n_hvck_g "i" ^ ")"];;

let s2n_hvck_share =
 ["read X24 s = word_add stackpointer (word 3456)";
  "read (memory :> bytes16 (word_add stackpointer (word 3420))) s = " ^
  s2n_hvck_g "i";
  "read (memory :> bytes64 (word_add stackpointer (word 3456))) s = " ^
  "word_add bdata (word(val (cur:int32) + 4))";
  "read (memory :> bytes32 (word_add stackpointer (word 3464))) s = " ^
  "word(" ^ s2n_hvck_len "i" ^ ")";
  "read (memory :> bytes16 (word_add stackpointer (word 3464))) s = " ^
  "word(" ^ s2n_hvck_len "i" ^ ")";
  "read (memory :> bytes32 (word_add stackpointer (word 3484))) s = " ^
  "word(" ^ s2n_hvck_len "i" ^ ")";
  "read (memory :> bytelist (word_add bdata (word(val (cur:int32) + 4)), " ^
  s2n_hvck_len "i" ^ ")) s = " ^ s2n_hvck_k "i"];;

let s2n_hvck_iter =
  ["read X23 s = word(i + 1)"; s2n_hvck_cursor "(i + 1)"];;

(* The state facts of the iteration that the searches keep: the verdicts   *)
(* and the client's resources, and the allocator (with the tables)          *)
let s2n_hvck_held = s2n_hvck_res;;

(* At 0x41294, after the ECC preferences *)
let s2n_hvck_B1 =
  s2n_hvck_q
   (s2n_hvck_common @ s2n_hvck_loop_regs @ s2n_hvck_iter @
    s2n_hvck_kept "i" @ s2n_hvck_held @ s2n_hvck_share @
    s2n_hvck_x27 @
    ["read X25 s = word_add stackpointer (word 3424)";
     "read X0 s = ep";
     "read (memory :> bytes64 (word_add stackpointer (word 3424))) s = ep";
     "read (memory :> bytes32 (word_add stackpointer (word 3480))) s = " ^
     "word 0";
     s2n_hvck_tables_tm; s2n_hvck_hkeep_tm "hh"]);;

(* At 0x41350, after the curves: the curve kept for the first i + 1        *)
(* entries, with the verdict bc for the entry i, and AWS-LC's region and    *)
(* the client's key after the parse (if any); the stuffer is unread unless  *)
(* the share was parsed as a curve's                                        *)
let s2n_hvck_B2_ex =
  "(?(bc:bool) (mm2:num) (ce2:int64). " ^
  "s2n_hvck_bit (V:int16->byte list->bool) (es:(int16#byte list)list) i bc" ^
  " /\\ " ^
  s2n_hvck_kept_cc s2n_hvck_ccf1 ^ " /\\ " ^
  "read (memory :> bytes (ka,kl)) s = mm2 /\\ " ^
  "read (memory :> bytes64 (word_add conn (word 656))) s = ce2 /\\ " ^
  s2n_hvck_pure_kex "mm2" "ce2" ^ " /\\ " ^
  s2n_hvck_pure_key "(i + 1)" s2n_hvck_ccf1 "mm2" "ce2" ^ ")";;

let s2n_hvck_B2 =
  s2n_hvck_q
   (s2n_hvck_common @ s2n_hvck_loop_regs @ s2n_hvck_iter @
    [s2n_hvck_B2_ex] @
    tl(s2n_hvck_kept "i") @ s2n_hvck_res_b @ s2n_hvck_share @
    ["read X25 s = word_add stackpointer (word 3424)";
     "((!j. j < nc ==> ~((cid:num->int16) j = " ^ s2n_hvck_g "i" ^ ")) " ^
     "==> read (memory :> bytes32 (word_add stackpointer (word 3480))) s = " ^
     "word 0)";
     s2n_hvck_tables_tm; s2n_hvck_hkeep_tm "hh"]);;

(* The facts of B2 with its verdict and AWS-LC's state fixed, for the       *)
(* hybrid groups                                                            *)
let s2n_hvck_held2 =
  [s2n_hvck_kept_cc s2n_hvck_ccf1;
   "read (memory :> bytes (ka,kl)) s = (mm2:num)";
   "read (memory :> bytes64 (word_add conn (word 656))) s = (ce2:int64)"] @
  s2n_hvck_res_b;;

(* ------------------------------------------------------------------------- *)
(* Frames with the allocator's regions (copies of the helpers of             *)
(* s2n_psk_parameters_wipe_secrets_proof.ml): C ,, C = C for the frame of    *)
(* the main loop, and the rule of ENSURES_WHILE_UP_TAC with it.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_HVCK_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_HVCK_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

(* ENSURES_SEQUENCE_TAC for frames with the allocator's regions (C ,, C = C *)
(* by S2N_HVCK_FRAME_IDEMPOT_RULE, or MAYCHANGE_IDEMPOT_TAC without)        *)
let S2N_HVCK_SEQUENCE_TAC =
  let pth = prove
   (`forall program_decodes pcounter pc' Q.
        C ,, C = C /\
        ensures step (\s. program_decodes s /\
                          read pcounter s = word pc'' /\
                          P s)
                     (\s. program_decodes s /\
                          read pcounter s = word pc' /\
                          Q s)
                     C /\
        ensures step (\s. program_decodes s /\
                          read pcounter s = word pc' /\
                          Q s)
                     R C
        ==> ensures step (\s. program_decodes s /\
                              read pcounter s = word pc'' /\
                              P s)
                          R C`,
    REWRITE_TAC[ENSURES_TRANS_SIMPLE]) in
  fun n q -> MATCH_MP_TAC pth THEN MAP_EVERY EXISTS_TAC [n;q] THEN
             BETA_TAC THEN CONJ_TAC THENL
              [W(fun (asl,w) ->
                 ACCEPT_TAC(S2N_HVCK_FRAME_IDEMPOT_RULE (rhs w))) ORELSE
               MAYCHANGE_IDEMPOT_TAC;
               ALL_TAC];;


let S2N_HVCK_WHILE_UP = prove
 (`!k pc1 pc2 (loopinvariant:num->A->bool).
     C ,, C = C /\
     ~(k = 0) /\
     ensures step (\s. program_decodes s /\
                       read pcounter s = word pc /\
                       precondition s)
                  (\s. program_decodes s /\
                       read pcounter s = word pc1 /\
                       loopinvariant 0 s)
                  C /\
     (!i. i < k /\ ~(i = k) /\ ~(k = 0) /\ 0 < k
          ==> ensures step (\s. program_decodes s /\
                                read pcounter s = word pc1 /\
                                loopinvariant i s)
                           (\s. program_decodes s /\
                                read pcounter s = word pc2 /\
                                loopinvariant (i + 1) s)
                           C) /\
     (!i. 0 < i /\ i < k /\ ~(i = k) /\ ~(i = 0) /\ ~(k = 0) /\ 0 < k
          ==> ensures step (\s. program_decodes s /\
                                read pcounter s = word pc2 /\
                                loopinvariant i s)
                           (\s. program_decodes s /\
                                read pcounter s = word pc1 /\
                                loopinvariant i s)
                           C) /\
     ensures step (\s. program_decodes s /\
                       read pcounter s = word pc2 /\
                       loopinvariant k s)
                  postcondition
                  C
     ==> ensures step
           (\s. program_decodes s /\
                read pcounter s = word pc /\
                precondition s)
           postcondition
           C`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [IMP_CONJ] THEN
  DISCH_THEN(LABEL_TAC "*" o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_TRANS_SIMPLE)) THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  USE_THEN "*" (fun th ->
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] th)) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  USE_THEN "*" (fun th ->
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] th)) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
   `~(k = 0) ==> k = (k - 1) + 1`)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE `~(k = 0) ==> k - 1 < k`)) THEN
  SPEC_TAC(`k - 1`,`j:num`) THEN MATCH_MP_TAC num_INDUCTION THEN
  ASM_REWRITE_TAC[ADD1] THEN CONJ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `0` o CONJUNCT1) THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `i:num`] THEN
  ASM_CASES_TAC `i + 1 < k` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ARITH_RULE `i + 1 < k ==> i < k`)) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "*" (fun th ->
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] th)) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN (MP_TAC o SPEC `i + 1`)) THEN
  MATCH_MP_TAC(TAUT
   `(p /\ r) /\ (q /\ s ==> t) ==> (p ==> q) ==> (r ==> s) ==> t`) THEN
  ASM_REWRITE_TAC[ENSURES_TRANS_SIMPLE] THEN ASM_ARITH_TAC);;

let S2N_HVCK_WHILE_UP_TAC k pc1 pc2 iv =
  MATCH_MP_TAC S2N_HVCK_WHILE_UP THEN
  MAP_EVERY EXISTS_TAC [k; pc1; pc2; iv] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [W(fun (asl,w) -> ACCEPT_TAC(S2N_HVCK_FRAME_IDEMPOT_RULE (rhs w)));
    ALL_TAC];;


(* ------------------------------------------------------------------------- *)
(* Existentials of the predicates: S2N_HVCK_EXPRE_TAC fixes those of the     *)
(* precondition (as variables of the same names, with the conjuncts that do  *)
(* not depend on the state as assumptions); S2N_HVCK_EXPOST_TAC ws ths       *)
(* instantiates the first existential conjunct of the postcondition with the *)
(* witnesses ws, simplified with ths. The frame c0 of the goal without the   *)
(* allocator's regions (S2N_HVCK_C0_TAC weakens the goal to it).             *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_ENSURES_EXISTS = prove
 (`!(P:A->armstate->bool) Q C.
     (!x. ensures arm (P x) Q C) ==> ensures arm (\s. ?x. P x s) Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_HVCK_EXPRE_TAC =
  let rec strip (asl,w as g) =
    let pre = rand(rator(rator w)) in
    let sv,bod = dest_abs pre in
    if is_exists bod then
      let v = fst(dest_exists bod) in
      (MATCH_MP_TAC S2N_HVCK_ENSURES_EXISTS THEN X_GEN_TAC v THEN
       CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV(TRY_CONV BETA_CONV)))) THEN
       strip) g
    else ALL_TAC g in
  CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV(ABS_CONV
    (REWRITE_CONV[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM]))))) THEN
  strip THEN GLOBALIZE_PRECONDITION_TAC;;

(* The implication of the weakened postcondition: the conjuncts kept as    *)
(* they are, and the existential with the variables vs instantiated with   *)
(* the witnesses ws (the assumptions are not stripped: they can contain    *)
(* existentials and disjunctions that are conjuncts of the goal as well).  *)
let S2N_HVCK_POST_IMP_TAC vs ws ths =
  let n = length ws in
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  W(fun (_,g) ->
    let gvs = fst(strip_exists g) in
    if length gvs >= n &&
       fst(chop_list n gvs) = fst(chop_list n vs)
    then MAP_EVERY EXISTS_TAC ws THEN ASM_REWRITE_TAC ths THEN NO_TAC
    else ASM_REWRITE_TAC ths THEN NO_TAC);;

let S2N_HVCK_EXPOST_TAC ws ths =
  W(fun (asl,w) ->
    let ensc,c = dest_comb w in
    let ensp,q = dest_comb ensc in
    let sv,body = dest_abs q in
    let cs = conjuncts body in
    let ex = find is_exists cs in
    let vs,b = strip_exists ex in
    let b0 = subst (zip ws (fst(chop_list (length ws) vs))) (list_mk_exists
               (snd(chop_list (length ws) vs),b)) in
    let b' = rhs(concl(REWRITE_CONV ths b0)) in
    let cs' = map (fun c -> if c = ex then b' else c) cs in
    let q' = mk_abs(sv,list_mk_conj cs') in
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q' THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN S2N_HVCK_POST_IMP_TAC vs ws ths;
      ALL_TAC]);;

(* S2N_HVCK_EXPOST_TAC with the witnesses by the names of the variables     *)
(* (some can have gone from the existential when its body was rewritten)   *)
let S2N_HVCK_EXPOST_NAMED_TAC wl ths =
  W(fun (asl,w) ->
    let ensc,c = dest_comb w in
    let ensp,q = dest_comb ensc in
    let sv,body = dest_abs q in
    let ex = find is_exists (conjuncts body) in
    let vs = fst(strip_exists ex) in
    S2N_HVCK_EXPOST_TAC (map (fun v -> assoc v wl) vs) ths);;

(* The arguments of the lemmas about the value of the client's key, and the *)
(* entries and curve of the iteration i (after the entry i)                 *)
let s2n_hvck_key_args =
  [`kv:num->int64->kex_obj option`; `ko:num->K`;
   `pt:num->byte list->byte list`; `nc:num`; `cp:num->int64`;
   `cid:num->int16`; `cnid:num->int32`; `cc0:int64`; `ce0:int64`];;

let s2n_hvck_ents1 = `SUB_LIST(0,i + 1) (es:(int16#byte list)list)`;;

let s2n_hvck_cc1 = parse_term s2n_hvck_ccf1;;

(* ------------------------------------------------------------------------- *)
(* The conjunct of the statement about the key of the client at the end:     *)
(* S2N_HVCK_CLAUSE_TAC weakens the postcondition of the goal by dropping it, *)
(* and proves it from the other conjuncts (the facts about AWS-LC's region   *)
(* and the client's key at the end) and the invariant for these values.      *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_is_clause t =
  is_imp t &&
  (try lhand t = `(cc0:int64) = word 0 /\ (ce0:int64) = word 0`
   with Failure _ -> false);;

let S2N_HVCK_CLAUSE_TAC =
  W(fun (asl,w) ->
    let ensc,c = dest_comb w in
    let ensp,q = dest_comb ensc in
    let sv,body = dest_abs q in
    let cs = conjuncts body in
    let cl = find s2n_hvck_is_clause cs in
    let q' = mk_abs(sv,list_mk_conj(filter (fun t -> not(t = cl)) cs)) in
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q' THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC S2N_HVCK_CLAUSE THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

let rec s2n_hvck_drop_regions tm =
  match tm with
    Comb(Comb(Const(",,",_) as op,a),b) ->
      (match b with
         Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),_)) -> a
       | _ -> mk_comb(mk_comb(op,a),s2n_hvck_drop_regions b))
  | _ -> failwith "s2n_hvck_drop_regions";;

let rec S2N_HVCK_C0_SUB_TAC (asl,w as g) =
  let c0 = lhand w and c = rand w in
  if c0 = c then MATCH_ACCEPT_TAC SUBSUMED_REFL g else
  match c with
    Comb(Comb(Const(",,",_),a),b) when
      (match b with
         Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),_)) -> true
       | _ -> false) && a = c0 ->
      (MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN
       REWRITE_TAC[SUBSUMED_REFL; MAYCHANGE_REGIONS_ID]) g
  | Comb(Comb(Const(",,",_),a),b) ->
      (MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
        [MATCH_ACCEPT_TAC SUBSUMED_REFL; S2N_HVCK_C0_SUB_TAC]) g
  | _ -> failwith "S2N_HVCK_C0_SUB_TAC";;

let S2N_HVCK_C0_TAC =
  W(fun (asl,w) ->
    let c = rand w in
    let c0 = s2n_hvck_drop_regions c in
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC c0 THEN
    CONJ_TAC THENL [S2N_HVCK_C0_SUB_TAC; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Facts for the entry i, before the iteration.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_BODY_SETUP_TAC =
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`;
                `i:num`] S2N_HVCK_ENTRY_BYTES) THEN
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
let s2n_hvck_EC =
  s2n_hvck_inv "j"
   (s2n_hvck_common @ s2n_hvck_loop_regs @ s2n_hvck_iter @
    s2n_hvck_kept "i" @ s2n_hvck_held @ s2n_hvck_share @
    s2n_hvck_x27 @
    ["read X25 s = word_add stackpointer (word 3424)";
     "read (memory :> bytes32 (word_add stackpointer (word 3480))) s = " ^
     "word 0";
     "read X2 s = word j"; "read X3 s = carr"; "read X4 s = word nc";
     s2n_hvck_tables_tm; s2n_hvck_hkeep_tm "hh"]);;

(* ------------------------------------------------------------------------- *)
(* The first index of a search, and the steps of the folds for the entry i.  *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_FIRST_INDEX = prove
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

let S2N_HVCK_CURVE_STEP = prove
 (`!nc cp cid csz cslot cc0 (es:(int16#byte list)list) vc b i.
     i < LENGTH es /\ LENGTH vc = i
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc0
          (s2n_key_share_zip_gcc13_O2 (SUB_LIST(0,i + 1) es)
            (APPEND vc [b])) =
         s2n_key_share_curve_step_gcc13_O2 nc cp cid csz cslot
          (s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc0
            (s2n_key_share_zip_gcc13_O2 (SUB_LIST(0,i) es) vc))
          (FST(EL i es),SND(EL i es),b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP S2N_HVCK_SUB_LIST_SUC) THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) S2N_HVCK_ZIP_SNOC
                   (rand(lhand w)))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[S2N_HVCK_CURVE_APPEND; s2n_key_share_curve_gcc13_O2]);;

let S2N_HVCK_KEM_STEP = prove
 (`!none nk kg kav kid kcv kkm kcs kpk kslot st (es:(int16#byte list)list)
    vk b i.
     i < LENGTH es /\ LENGTH vk = i
     ==> s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot st
          (s2n_key_share_zip_gcc13_O2 (SUB_LIST(0,i + 1) es)
            (APPEND vk [b])) =
         s2n_key_share_kem_step_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk
          kslot
          (s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot
            st (s2n_key_share_zip_gcc13_O2 (SUB_LIST(0,i) es) vk))
          (FST(EL i es),SND(EL i es),b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP S2N_HVCK_SUB_LIST_SUC) THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) S2N_HVCK_ZIP_SNOC
                   (rand(lhand w)))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[S2N_HVCK_KEM_APPEND; s2n_key_share_kem_gcc13_O2]);;

(* A share that is not accepted keeps what was kept *)
let S2N_HVCK_CURVE_STEP_F = prove
 (`!nc cp cid csz cslot cc e.
     s2n_key_share_curve_step_gcc13_O2 nc cp cid csz cslot cc
      (FST e,SND e,F) = cc`,
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

let S2N_HVCK_KEM_STEP_F = prove
 (`!none nk kg kav kid kcv kkm kcs kpk kslot (st:int64#int64#int64) e.
     s2n_key_share_kem_step_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot
      st (FST e,SND e,F) = st`,
  REWRITE_TAC[S2N_KEY_SHARE_KEM_STEP_GCC13_O2_EQ] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The curves for the entry i.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_ZX8 = prove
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

let s2n_hvck_cci = parse_term(s2n_hvck_ccf "i");;

let s2n_hvck_gi = parse_term(s2n_hvck_g "i");;

let s2n_hvck_ki = parse_term(s2n_hvck_k "i");;

let s2n_hvck_P1 =
  mk_abs(`j:num`,
    mk_disj(mk_eq(`(cp:num->int64) j`,s2n_hvck_cci),
            mk_conj(`~((cslot:num->int64) j = word 0)`,
                    mk_eq(`(cid:num->int16) j`,s2n_hvck_gi))));;

let s2n_hvck_ccf1b b =
  subst [b,`bc:bool`] (parse_term s2n_hvck_ccf1);;

(* The search index m1 of the curves, and the curve kept after the entry i  *)
(* for the verdict bc (the step of the fold at m1)                          *)
let S2N_HVCK_ECC_SETUP_TAC =
  ABBREV_TAC (mk_eq(`m1:num`,
    list_mk_comb(`s2n_key_share_first_gcc13_O2`,[`nc:num`; s2n_hvck_P1])))
  THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HVCK_FIRST_INDEX o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `m1:num`)) THEN
  BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (mk_forall(`bc:bool`,mk_eq(s2n_hvck_ccf1b `bc:bool`,
     mk_cond(list_mk_conj
      [`m1 < nc`; mk_neg(mk_eq(`(cp:num->int64) m1`,s2n_hvck_cci));
       mk_eq(mk_comb(`LENGTH:byte list->num`,s2n_hvck_ki),
             `val((csz:num->byte) m1)`); `bc:bool`],
      `(cp:num->int64) m1`,s2n_hvck_cci))))
  ASSUME_TAC THENL
   [X_GEN_TAC `bc:bool` THEN
    MP_TAC(ISPECL [`nc:num`; `cp:num->int64`; `cid:num->int16`;
                   `csz:num->byte`; `cslot:num->int64`; `cc0:int64`;
                   `es:(int16#byte list)list`; `vc:bool list`; `bc:bool`;
                   `i:num`] S2N_HVCK_CURVE_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nc < 256` ASSUME_TAC THENL
   [UNDISCH_TAC `nc <= 4` THEN ARITH_TAC; ALL_TAC];;

let s2n_hvck_cc1_th asl =
  snd(find (fun (_,th) ->
    let c = concl th in
    is_forall c && is_eq(snd(dest_forall c)) &&
    (try fst(dest_const(fst(strip_comb(lhs(snd(dest_forall c)))))) =
         "s2n_key_share_curve_gcc13_O2"
     with Failure _ -> false)) asl);;

(* B2 with the verdict F (no parse): the curve kept, AWS-LC's region and    *)
(* the client's key unchanged                                               *)
(* The value of the client's key for the entries before i + 1, the curve    *)
(* kept before the entry i and the state at the start of the iteration       *)
let S2N_HVCK_STEP_TAC =
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("s2n_hvck_key",_),args ->
        if length args = 12 &&
           el 8 args = `SUB_LIST(0,i) (es:(int16#byte list)list)`
        then ASSUME_TAC(MATCH_MP S2N_HVCK_STEP
               (CONJ (ASSUME `i < LENGTH(es:(int16#byte list)list)`) th))
        else failwith "S2N_HVCK_STEP_TAC"
    | _ -> failwith "S2N_HVCK_STEP_TAC");;

(* An entry that is not parsed has the verdict V of the model for its       *)
(* verdict bc (the fold of the entries does not use it, since one of the    *)
(* other conditions of the step fails: S2N_HVCK_NEQ_SYM gives the inequality *)
(* of the facts in the direction that the condition has)                     *)

let S2N_HVCK_NEQ_SYM = prove
 (`!(a:num) b. ~(a = b) ==> ((b = a) <=> F)`,
  MESON_TAC[]);;

let S2N_HVCK_B2F_TAC =
  W(fun (asl,w) ->
    let swapped = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_neg c && is_eq(rand c) && type_of(lhand(rand c)) = `:num`
      then MATCH_MP S2N_HVCK_NEQ_SYM th else fail()) asl in
    S2N_HVCK_STEP_TAC THEN
    S2N_HVCK_EXPOST_NAMED_TAC
     [`bc:bool`,`(V:int16->byte list->bool)
                  (FST(EL i (es:(int16#byte list)list))) (SND(EL i es))`;
      `mm2:num`,`mm:num`; `ce2:int64`,`ce:int64`]
     ([s2n_hvck_cc1_th asl; s2n_hvck_bit; LT_REFL] @ swapped));;

let s2n_hvck_zx8nc =
  MP (SPEC `nc:num` S2N_HVCK_ZX8) (ASSUME `nc < 256`);;

(* The facts of the tables at the numeral index j of the curves *)
let S2N_HVCK_INST_CP_TAC j lth =
  let jt = mk_small_numeral j in
  FIRST_ASSUM(fun th ->
    if s2n_hvck_is_tables (concl th) &&
       free_in `s0:armstate` (concl th) then
     let th' = CONJUNCT1(REWRITE_RULE[s2n_hvck_tables] th) in
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[WORD_ADD_0]
        (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC jt th') lth))))
    else failwith "S2N_HVCK_INST_CP_TAC") THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && free_in `cp:num->int64` (concl th) &&
       free_in `carr:int64` (concl th) && free_in `word 0:int64` (concl th) &&
       not(free_in `read:(armstate,int64)component->armstate->int64`
             (concl th))
    then STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
           (REWRITE_RULE[ALL] (MP (SPEC jt th) lth)))
    else failwith "S2N_HVCK_INST_CP_TAC 2");;

let s2n_hvck_wpEC = s2n_hvck_wp 0x412d4 s2n_hvck_EC;;

let S2N_HVCK_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_HVCK_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_HVCK_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_HVCK_RUN_TAC: no decoding" in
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
                           failwith "S2N_HVCK_RUN_TAC: TLS variable")
              | None -> failwith "S2N_HVCK_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_HVCK_CMP16 = prove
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

let S2N_HVCK_WORD_EQ_SMALL = prove
 (`!a b. a < 256 /\ b < 256 ==> (word a:int64 = word b <=> a = b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `a MOD 2 EXP 64 = a /\ b MOD 2 EXP 64 = b`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MAP_EVERY UNDISCH_TAC [`a < 256`; `b < 256`] THEN ARITH_TAC);;

(* PC resolution with the numeral words and numbers evaluated *)
let S2N_HVCK_PCN_TAC ths =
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
let S2N_HVCK_PCRES_TAC thss =
  let pcfact (asl,w) =
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct) asl) in
  let resolved = W(fun g -> if is_cond(rand(concl(pcfact g))) then
                              FAIL_TAC "unresolved" else ALL_TAC) in
  W(fun g -> if is_cond(rand(concl(pcfact g)))
             then FIRST (map (fun ths -> S2N_PC_TAC ths THEN resolved) thss @
                         map (fun ths -> S2N_HVCK_PCN_TAC ths THEN resolved)
                             thss)
             else FAIL_TAC "no branch");;

let S2N_HVCK_RUNSUB_TAC subs stops thss =
  let run = S2N_HVCK_RUN_TAC (s2n_hvck_ex,subs,stops) in
  let pccond (asl,w) =
    try let pct = mk_comb(`read PC:armstate->int64`,rand w) in
        is_cond(rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl))))
    with Failure _ -> false in
  let rec runs g =
    (run THEN W(fun g' -> if pccond g'
                          then S2N_HVCK_PCRES_TAC thss THEN runs
                          else ALL_TAC)) g in
  runs;;

let S2N_HVCK_RUNS_TAC stops thss = S2N_HVCK_RUNSUB_TAC [] stops thss;;

let s2n_hvck_ecc_thss =
  [[S2N_HVCK_CMP16]; [VAL_EQ_0; WORD_SUB_EQ_0]];;

(* An iteration of the search of the curves at the numeral index j that    *)
(* does not stop                                                           *)
let S2N_HVCK_ECC_ITER_TAC j =
  let jt = mk_small_numeral j and j1 = mk_small_numeral (j + 1) in
  let run = S2N_HVCK_RUNS_TAC [0x412d4; 0x41350; 0x41340]
              s2n_hvck_ecc_thss in
  S2N_HVCK_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` jt `nc:num`) ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = mk_binop `(<):num->num->bool`
                   (mk_binop `(+):num->num->num` jt `1`) `nc:num`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`word:num->int64`,j1),`word nc:int64`)))
  ASSUME_TAC THENL
   [MP_TAC(SPECL [j1; `nc:num`] S2N_HVCK_WORD_EQ_SMALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
    THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = mk_binop `(<):num->num->bool`
                   (mk_binop `(+):num->num->num` jt `1`) `nc:num`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_HVCK_INST_CP_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nc:num`)) THEN
  FIRST_X_ASSUM(fun th -> if is_neg(concl th) && is_disj(dest_neg(concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[DE_MORGAN_THM] th))
    else failwith "") THEN
  ASM_CASES_TAC (mk_eq(mk_comb(`cslot:num->int64`,jt),`word 0:int64`)) THENL
   [ARM_STEPS_TAC s2n_hvck_ex [1] THEN run THEN S2N_FINAL_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC s2n_hvck_ex [1] THEN run THEN S2N_FINAL_TAC];;

(* nonoverlapping (r,n) (B,M) for the regions B of the frame, from the     *)
(* facts about an enclosing region of r                                    *)
let s2n_hvck_frame_regions =
  [`conn:int64,4280`; `stackpointer:int64,3600`; `tlsb:int64,36`;
   `extension:int64,40`; `ka:int64,kl:num`];;

let S2N_HVCK_SEP_TAC rs =
  MAP_EVERY (fun (r,n) ->
    MAP_EVERY (fun b ->
      let tm = list_mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                            [mk_pair(r,mk_small_numeral n); b]) in
      SUBGOAL_THEN tm ASSUME_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE S2N_HVCK_SUBREGION_TAC; ALL_TAC])
     s2n_hvck_frame_regions) rs;;

(* The facts of the tables at the index jt (a term) of the curves *)
let S2N_HVCK_INST_CPT_TAC jt lth =
  FIRST_ASSUM(fun th ->
    if s2n_hvck_is_tables (concl th) &&
       free_in `s0:armstate` (concl th) then
     let th' = CONJUNCT1(REWRITE_RULE[s2n_hvck_tables] th) in
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[WORD_ADD_0]
        (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC jt th') lth))))
    else failwith "S2N_HVCK_INST_CPT_TAC") THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && free_in `cp:num->int64` (concl th) &&
       free_in `carr:int64` (concl th) && free_in `word 0:int64` (concl th) &&
       not(free_in `read:(armstate,int64)component->armstate->int64`
             (concl th))
    then STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
           (REWRITE_RULE[ALL] (MP (SPEC jt th) lth)))
    else failwith "S2N_HVCK_INST_CPT_TAC 2");;

(* The facts about the NID and the share size of the curve j (the curves of *)
(* the preferences are those of the image): the NID is one of the four and   *)
(* ssz of it is the share size, as separate facts (not split on the NID)     *)
let S2N_HVCK_INST_NID_TAC jt lth =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && free_in `ssz:num->num` (concl th) &&
       not(free_in `V:int16->byte list->bool` (concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC jt th) lth))
    else failwith "S2N_HVCK_INST_NID_TAC");;

let s2n_hvck_M1 =
  s2n_hvck_q
   (s2n_hvck_common @ s2n_hvck_loop_regs @ s2n_hvck_iter @
    s2n_hvck_kept "i" @ s2n_hvck_held @ s2n_hvck_share @
    ["read X25 s = word_add stackpointer (word 3424)";
     "read (memory :> bytes32 (word_add stackpointer (word 3480))) s = " ^
     "word 0";
     "read X1 s = (cp:num->int64) m1";
     "read X28 s = word_add conn (word 512)";
     s2n_hvck_tables_tm; s2n_hvck_hkeep_tm "hh"]);;

let S2N_HVCK_NUM_SPLIT_TAC v n =
  (* v < n (a numeral) known: split v into its values *)
  let vs = map (fun k -> mk_eq(v,mk_small_numeral k)) (0--(n-1)) in
  SUBGOAL_THEN (list_mk_disj vs) MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = mk_binop `(<):num->num->bool` v (mk_small_numeral n))) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC;;

let s2n_hvck_ecc_run =
  S2N_HVCK_RUNS_TAC [0x412d4; 0x41350; 0x41340] s2n_hvck_ecc_thss;;

(* The search stops at the curve kept, at the numeral index j *)
let S2N_HVCK_ECC_STOP_TAC j =
  let jt = mk_small_numeral j in
  S2N_HVCK_B2F_TAC THEN
  S2N_HVCK_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_HVCK_INST_CP_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nc:num`)) THEN
  SUBGOAL_THEN (mk_neg(mk_eq(s2n_hvck_cci,`word 0:int64`))) ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      mk_neg(mk_eq(mk_comb(`cp:num->int64`,jt),`word 0:int64`)))) THEN
    FIRST_ASSUM(fun th -> if concl th =
      mk_eq(mk_comb(`cp:num->int64`,jt),s2n_hvck_cci)
      then REWRITE_TAC[th] else failwith "");
    ALL_TAC] THEN
  ARM_STEPS_TAC s2n_hvck_ex [1] THEN s2n_hvck_ecc_run THEN
  S2N_FINAL_TAC;;

(* The search finds the curve with the code at the numeral index j *)
let S2N_HVCK_ECC_MATCH_TAC j =
  let jt = mk_small_numeral j in
  S2N_HVCK_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_HVCK_INST_CP_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nc:num`)) THEN
  ARM_STEPS_TAC s2n_hvck_ex [1] THEN s2n_hvck_ecc_run THEN
  S2N_FINAL_TAC;;

(* No curve has the code: the last iteration, at nc - 1 = j *)
let S2N_HVCK_ECC_NOMATCH_TAC n =
  let j = n - 1 in
  let jt = mk_small_numeral j and nt = mk_small_numeral n in
  S2N_HVCK_B2F_TAC THEN
  S2N_HVCK_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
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
  S2N_HVCK_INST_CP_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt nt)) THEN
  FIRST_X_ASSUM(fun th -> if is_neg(concl th) && is_disj(dest_neg(concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[DE_MORGAN_THM] th))
    else failwith "") THEN
  ASM_CASES_TAC (mk_eq(mk_comb(`cslot:num->int64`,jt),`word 0:int64`)) THENL
   [ARM_STEPS_TAC s2n_hvck_ex [1] THEN s2n_hvck_ecc_run THEN
    S2N_FINAL_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC s2n_hvck_ex [1] THEN s2n_hvck_ecc_run THEN
    S2N_FINAL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The parsing of the share for the curve matched (m1), and the end of the   *)
(* search of the curves.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_SP_BOUND = prove
 (`!sp:int64 k. 3600 <= val(word_add sp (word 3600)) /\ k <= 3600
                ==> k <= val(word_add sp (word k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ 3600 MOD 2 EXP 64 = 3600`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `k <= 3600` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + 3600 < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + k) MOD 2 EXP 64 = val sp + k`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MAP_EVERY UNDISCH_TAC [`val(sp:int64) + 3600 < 2 EXP 64`; `k <= 3600`]
      THEN ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `3600 <= (val(sp:int64) + 3600) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + 3600) MOD 2 EXP 64 = (val sp + 3600) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    MAP_EVERY UNDISCH_TAC [`~(val(sp:int64) + 3600 < 2 EXP 64)`;
                           `val(sp:int64) < 2 EXP 64`] THEN ARITH_TAC;
    MAP_EVERY UNDISCH_TAC [`val(sp:int64) < 2 EXP 64`] THEN ARITH_TAC]);;

let S2N_HVCK_CMP_LEN8 = prove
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

let s2n_hvck_aws_args =
  [`tga:int64`; `pnf:int64`; `stf:int64`; `s1f:int64`; `cnf:int64`;
   `pif:int64`; `scf:int64`; `pgf:int64`; `cff:int64`; `pff:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ka:int64`; `kl:num`;
   `kv:num->int64->kex_obj option`; `ko:num->K`;
   `pt:num->byte list->byte list`];;

(* The verdict of the library on the share of the entry i: the decoder says *)
(* that the parameters keep a key (pk is not NULL) exactly when the point is *)
(* valid (ptv (val (cnid m1)) k), which is the verdict V of the model for    *)
(* the entry (the link of the verdicts, for the curve m1 that matches the    *)
(* entry and the share of its size). The split on pk, with the facts V g k   *)
(* or ~V g k (g, k the code and the share of the entry) as assumptions, and  *)
(* the equivalences dropped (they would rewrite the cases).                  *)

let S2N_HVCK_VERDICT_TAC : tactic = fun (asl,w) ->
  let pk0 = `pk:int64 = word 0` in
  let iff = snd(find (fun (_,th) -> let c = concl th in
    is_eq c && type_of(lhs c) = bool_ty && lhs c = mk_neg pk0) asl) in
  let link = snd(find (fun (_,th) -> let c = concl th in
    is_forall c && free_in `V:int16->byte list->bool` c &&
    free_in `ptv:num->byte list->bool` c) asl) in
  let k = `SND(EL i (es:(int16#byte list)list))` in
  let cid_eq = snd(find (fun (_,th) -> concl th =
    `(cid:num->int16) m1 = FST(EL i (es:(int16#byte list)list))`) asl) in
  let len_eq = snd(find (fun (_,th) -> concl th =
    mk_eq(`val((csz:num->byte) m1)`,
          mk_comb(`LENGTH:byte list->num`,k))) asl) in
  let lt = snd(find (fun (_,th) -> concl th = `m1 < nc`) asl) in
  let inst = REWRITE_RULE[cid_eq]
    (MP (SPECL [`m1:num`; k] link) (CONJ lt (SYM len_eq))) in
  let thv = TRANS iff inst in
  (FIRST_X_ASSUM(fun th -> if concl th = concl iff then ALL_TAC else NO_TAC)
   THEN ASM_CASES_TAC pk0 THENL
    [ASSUME_TAC(REWRITE_RULE[ASSUME pk0] thv);
     ASSUME_TAC(REWRITE_RULE[ASSUME(mk_neg pk0)] thv)]) (asl,w);;

(* The parse of the curve's share into the new parameters at sp + 3496, and *)
(* the split on the key pk that it leaves                                   *)
let s2n_hvck_pecc_tac k =
  s2n_hvck_sim
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ([`word_add stackpointer (word 3456):int64`; `cpm:int64`;
     `word_add stackpointer (word 3496):int64`;
     `word_add bdata (word(val(cur:int32) + 4)):int64`; `word 0:int32`;
     `word(LENGTH(SND(EL i (es:(int16#byte list)list)))):int32`;
     `(csz:num->byte) m1`; `(cnid:num->int32) m1`;
     `SND(EL i (es:(int16#byte list)list))`; `mm:num`; `pc:num`;
     `read X30 s`; `read SP s`] @ s2n_hvck_aws_args @
    [`ptv:num->byte list->bool`; `ssz:num->num`]) k THEN
  S2N_HVCK_VERDICT_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_cond(concl th) && free_in `pk:int64` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* s2n_ecc_evp_params_free of the parameters at x0, with their key and      *)
(* AWS-LC's region at the call                                              *)
let s2n_hvck_pfree_tac k =
  let pfth =
    REWRITE_RULE[s2n_ks_params_free_contract_gcc13_O2]
     (ASSUME `s2n_ks_params_free_contract_gcc13_O2 pc 3104 pff ea el ev ka kl
               (kv:num->int64->kex_obj option) (ko:num->K)`) in
  W(fun (asl,w) ->
    let s = rand w in
    let value t =
      rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhs(concl th) = t) asl))) in
    let x0 = value (mk_comb(`read X0:armstate->int64`,s)) in
    let ka0 = mk_binop `word_add:int64->int64->int64` x0 `word 8:int64` in
    let ka1 = try rhs(concl(NORMALIZE_RELATIVE_ADDRESS_CONV ka0))
              with Failure _ -> ka0 in
    let rd = vsubst [ka1,`a:int64`; s,`s:armstate`]
               `read (memory :> bytes64 a) s` in
    let key = try value rd with Failure _ -> rd in
    let m = value (vsubst [s,`s:armstate`]
                     `read (memory :> bytes(ka,kl)) s`) in
    s2n_hvck_sim pfth [x0; key; m; `read X30 s`; `read SP s`] k);;

let s2n_hvck_pecc_subs =
  [layout "s2n_client_key_share_parse_ecc", s2n_hvck_pecc_tac;
   layout "s2n_ecc_evp_params_free", s2n_hvck_pfree_tac];;

let s2n_hvck_pecc_thss =
  [[GEN `b:byte` (MP (SPECL [`LENGTH(SND(EL i (es:(int16#byte list)list)))`;
                              `b:byte`] S2N_HVCK_CMP_LEN8)
       (ASSUME `LENGTH(SND(EL i (es:(int16#byte list)list))) < 65536`))];
   [VAL_EQ_0; WORD_SUB_EQ_0]];;

(* The data of the share are not NULL *)
let S2N_HVCK_DATA_NZ_TAC =
  SUBGOAL_THEN `~(word_add bdata (word(val(cur:int32) + 4)):int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_ADD_NONZERO THEN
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

(* The client's key ce at the free of the client's parameters: NULL or a key *)
(* of the region m' after the parse                                         *)
let S2N_HVCK_CE_KEPT_TAC =
  SUBGOAL_THEN
   `ce = word 0 \/
    ?w. (kv:num->int64->kex_obj option) m' ce = SOME(Kex_pkey w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_KEY_KEPT THEN
    MAP_EVERY EXISTS_TAC [`ko:num->K`; `mm:num`; `pk:int64`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) =
          "s2n_ks_recv_kex_gcc13_O2" &&
          free_in `mm:num` (concl th)
      with Failure _ -> false)) THEN
    REWRITE_TAC[s2n_ks_recv_kex_gcc13_O2] THEN MESON_TAC[];
    ALL_TAC];;

(* The end of the parse: B2 with the verdict (pk not NULL), the region and  *)
(* the client's key and the value of the key (for the entries up to i)      *)
let S2N_HVCK_ECC_PARSE_END_TAC =
  W(fun (asl,w) ->
    let cth = s2n_hvck_cc1_th asl in
    if can (find (fun (_,th) -> concl th = `pk:int64 = word 0`)) asl then
      S2N_FINAL_TAC THEN
      MAP_EVERY EXISTS_TAC [`F`; `m'':num`; `ce:int64`] THEN
      ASM_REWRITE_TAC[cth; s2n_hvck_bit] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_HVCK_KEX_FRAME0 THEN EXISTS_TAC `mm:num` THEN
        ASM_REWRITE_TAC[] THEN
        TRY(FIRST_X_ASSUM(MP_TAC o check (fun th ->
              is_imp(concl th) && is_eq(rand(concl th)) &&
              lhs(rand(concl th)) = `m'':num`)) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          try fst(dest_const(fst(strip_comb(concl th)))) = "evp_kex_frame" &&
              free_in `mm:num` (concl th)
          with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC S2N_HVCK_FRAME THEN
        MAP_EVERY EXISTS_TAC [`ko:num->K`; `mm:num`; `pk:int64`] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          ASM_REWRITE_TAC[] THEN MESON_TAC[]]]
    else
      S2N_FINAL_TAC THEN
      MAP_EVERY EXISTS_TAC [`T`; `m''':num`; `pk:int64`] THEN
      ASM_REWRITE_TAC[cth; s2n_hvck_bit] THEN
      TRY(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            is_imp(concl th) && is_eq(rand(concl th)) &&
            lhs(rand(concl th)) = `m''':num`)) THEN
          REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_HVCK_KEX_NEWCE THEN
        MAP_EVERY EXISTS_TAC [`mm:num`; `ce:int64`; `m':num`] THEN
        EXISTS_TAC
         `Evp_pkey_public (val((cnid:num->int32) m1))
            (pt (val((cnid:num->int32) m1))
                (SND(EL i (es:(int16#byte list)list))))` THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HVCK_KEX_CE o check (fun th ->
          match strip_comb(concl th) with
            Const("s2n_ks_recv_kex_gcc13_O2",_),[_;_;_;_;_;mm0;_;_] ->
              mm0 = `mm:num`
          | _ -> false)) THEN
        SUBGOAL_THEN
         `MEM ((cid:num->int16) m1,SND(EL i (es:(int16#byte list)list)))
              (SUB_LIST(0,i + 1) es)` ASSUME_TAC THENL
         [MATCH_MP_TAC S2N_HVCK_MEM_ENTRY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC S2N_HVCK_NEWCE THEN
        MAP_EVERY EXISTS_TAC [`ko:num->K`; `mm:num`; `ce:int64`; `m':num`;
                              `m1:num`;
                              `SND(EL i (es:(int16#byte list)list))`] THEN
        ASM_REWRITE_TAC[]]);;

(* The bytes of the share apart from the connection, the stack, the TLS    *)
(* block and AWS-LC's region                                              *)
let S2N_HVCK_ESEP_TAC =
  let addr = `word_add bdata (word(val(cur:int32) + 4)):int64`
  and len = mk_comb(`LENGTH:byte list->num`,s2n_hvck_ki) in
  MAP_EVERY (fun b ->
    let tm = list_mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                          [mk_pair(addr,len); b]) in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HVCK_NONOVERLAPPING_SUB THEN
      EXISTS_TAC `val(bsize:int32)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE
        (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
        MAP_EVERY UNDISCH_TAC
         [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
             (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
           LENGTH(SND(EL i es)) <= val(wc:int32)`;
          `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
             (SUB_LIST(0,i) (es:(int16#byte list)list))) = val(cur:int32)`;
          `val(wc:int32) <= val(bsize:int32)`] THEN
        ARITH_TAC];
      ALL_TAC])
   [`conn:int64,4280`; `stackpointer:int64,3600`; `tlsb:int64,36`;
    `ka:int64,kl:num`];;

let S2N_HVCK_ECC_PARSE_TAC =
  let runs = S2N_HVCK_RUNSUB_TAC s2n_hvck_pecc_subs [0x41350]
               s2n_hvck_pecc_thss in
  S2N_HVCK_STEP_TAC THEN
  SUBGOAL_THEN
   (mk_neg(mk_forall(`j:num`,mk_imp(`j < nc`,
      mk_neg(mk_eq(`(cid:num->int16) j`,s2n_hvck_gi))))))
  ASSUME_TAC THENL
   [REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `m1:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_HVCK_DATA_NZ_TAC THEN
  SUBGOAL_THEN
   `~(word_add (word_add bdata (word(val(cur:int32) + 4)))
               (word(val(word 0:int32))) = word 0:int64)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_0; WORD_ADD_0]; ALL_TAC] THEN
  ASM_CASES_TAC (mk_eq(`val((csz:num->byte) m1)`,
                       mk_comb(`LENGTH:byte list->num`,s2n_hvck_ki))) THENL
   [ABBREV_TAC `cpm = (cp:num->int64) m1` THEN S2N_HVCK_KEEP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    S2N_HVCK_ENTRY_FACTS_TAC "s0" `i:num` `cur:int32` THEN
    S2N_HVCK_INST_CPT_TAC `m1:num` (ASSUME `m1 < nc`) THEN
    S2N_HVCK_INST_NID_TAC `m1:num` (ASSUME `m1 < nc`) THEN
    RULE_ASSUM_TAC(fun th ->
      if concl th = `(cp:num->int64) m1 = cpm` then th
      else REWRITE_RULE[ASSUME `(cp:num->int64) m1 = cpm`] th) THEN
    S2N_HVCK_SEP_TAC [`cpm:int64`,32] THEN
    S2N_HVCK_ESEP_TAC THEN
    ASSUME_TAC(SPEC (mk_comb(`LENGTH:byte list->num`,s2n_hvck_ki))
      (ARITH_RULE `!n. 0 + n <= n /\ n <= n`)) THEN
    ASSUME_TAC WORD_ADD_0 THEN
    ARM_STEPS_TAC s2n_hvck_ex [1] THEN
    S2N_HVCK_RUNSUB_TAC s2n_hvck_pecc_subs [0x41350; 0x41540]
      s2n_hvck_pecc_thss THEN
    W(fun (asl,w) ->
      if can (find (fun (_,th) -> concl th = `pk:int64 = word 0`)) asl
      then ALL_TAC else S2N_HVCK_CE_KEPT_TAC) THEN
    runs THEN S2N_HVCK_ECC_PARSE_END_TAC;
    S2N_HVCK_B2F_TAC THEN S2N_HVCK_KEEP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    S2N_HVCK_ENTRY_FACTS_TAC "s0" `i:num` `cur:int32` THEN
    S2N_HVCK_INST_CPT_TAC `m1:num` (ASSUME `m1 < nc`) THEN
    ARM_STEPS_TAC s2n_hvck_ex [1] THEN runs THEN S2N_FINAL_TAC];;

let S2N_HVCK_ECC_ITERS_TAC =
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
   (map S2N_HVCK_ECC_ITER_TAC (0--2));;

let S2N_HVCK_ECC_FINAL_TAC =
  ASM_CASES_TAC `m1 < nc` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `m1 < nc`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `m1 < 4` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m1 < nc`; `nc <= 4`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC (mk_eq(`(cp:num->int64) m1`,s2n_hvck_cci)) THENL
     [S2N_HVCK_NUM_SPLIT_TAC `m1:num` 4 THENL
       (map S2N_HVCK_ECC_STOP_TAC (0--3));
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
        free_in `m1:num` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      S2N_HVCK_SEQUENCE_TAC `pc + 0x41340` s2n_hvck_M1 THEN
      CONJ_TAC THENL
       [S2N_HVCK_NUM_SPLIT_TAC `m1:num` 4 THENL
         (map S2N_HVCK_ECC_MATCH_TAC (0--3));
        S2N_HVCK_ECC_PARSE_TAC]];
    SUBGOAL_THEN `m1:num = nc` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m1 <= nc`; `~(m1 < nc)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN
    SUBGOAL_THEN `nc = 1 \/ nc = 2 \/ nc = 3 \/ nc = 4` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`nc <= 4`; `~(nc = 0)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
     (map S2N_HVCK_ECC_NOMATCH_TAC (1--4))];;

let S2N_HVCK_ECC_TAC =
  S2N_HVCK_ECC_SETUP_TAC THEN
  ASM_CASES_TAC `nc = 0` THENL
   [SUBGOAL_THEN `m1 = 0` ASSUME_TAC THENL
     [UNDISCH_TAC `m1 <= nc` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    (* nc = 0 rewrites the goal and not the facts of the value of the key *)
    RULE_ASSUM_TAC(fun th ->
      match strip_comb(concl th) with
        Const("s2n_hvck_key",_),_ -> REWRITE_RULE[ASSUME `nc = 0`] th
      | _ -> th) THEN
    S2N_HVCK_B2F_TAC THEN
    S2N_HVCK_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC s2n_hvck_ex (1--2) THEN S2N_PC_TAC[s2n_hvck_zx8nc] THEN
    S2N_FINAL_TAC;
    S2N_HVCK_SEQUENCE_TAC `pc + 0x412d4` (s2n_hvck_at s2n_hvck_EC `0`)
    THEN CONJ_TAC THENL
     [S2N_HVCK_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC s2n_hvck_ex (1--2) THEN
      S2N_PC_TAC[s2n_hvck_zx8nc] THEN
      ARM_STEPS_TAC s2n_hvck_ex (3--5) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[s2n_hvck_zx8nc]) THEN
      S2N_FINAL_TAC;
      MATCH_MP_TAC(BETA_RULE(ISPECL
        [`if m1 < nc then m1 else nc - 1`; s2n_hvck_wpEC]
        S2N_HVCK_WHILE)) THEN
      CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC; CONJ_TAC] THENL
       [S2N_HVCK_ECC_ITERS_TAC; S2N_HVCK_ECC_FINAL_TAC]]];;

(* ------------------------------------------------------------------------- *)
(* The hybrid groups for the entry i: the search (from 0x41350) up to the    *)
(* group kept or matched (m2).                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_ksti = parse_term(s2n_hvck_kst "i");;

let s2n_hvck_P2 =
  mk_abs(`j:num`,
    mk_conj(`(kav:num->bool) j`,
     mk_disj(mk_eq(`(kg:num->int64) j`,mk_comb(`FST:int64#int64#int64->int64`,
                                               s2n_hvck_ksti)),
             mk_conj(`~((kslot:num->int64) j = word 0)`,
                     mk_eq(`(kid:num->int16) j`,s2n_hvck_gi)))));;

let s2n_hvck_kst1b b =
  subst [b,`bk:bool`]
   (parse_term(s2n_hvck_kst_v "(i + 1)" "(APPEND (vk:bool list) [bk])"));;

let S2N_HVCK_LENGTH_SNOC = prove
 (`!(l:A list) x. LENGTH(APPEND l [x]) = LENGTH l + 1`,
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ONE]);;

(* The search index m2 of the hybrid groups, and the triple kept after the *)
(* entry i for the verdict bk                                              *)
let S2N_HVCK_KEM_SETUP_TAC =
  ABBREV_TAC (mk_eq(`m2:num`,
    list_mk_comb(`s2n_key_share_first_gcc13_O2`,[`nk:num`; s2n_hvck_P2])))
  THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HVCK_FIRST_INDEX o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `m2:num`)) THEN
  BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (mk_forall(`bk:bool`,mk_eq(s2n_hvck_kst1b `bk:bool`,
     mk_cond(list_mk_conj
      [`m2 < nk`;
       mk_neg(mk_eq(`(kg:num->int64) m2`,
                    mk_comb(`FST:int64#int64#int64->int64`,s2n_hvck_ksti)));
       mk_eq(mk_comb(`LENGTH:byte list->num`,s2n_hvck_ki),
             `val((kcs:num->byte) m2) + val((kpk:num->int16) m2)`);
       `bk:bool`],
      `(kg:num->int64) m2,(kkm:num->int64) m2,
       (if (kcv:num->int64) m2 = word (pc + 1017488) then word 0
        else kcv m2)`,s2n_hvck_ksti))))
  ASSUME_TAC THENL
   [X_GEN_TAC `bk:bool` THEN
    MP_TAC(ISPECL [`word (pc + 1017488):int64`; `nk:num`; `kg:num->int64`;
                   `kav:num->bool`; `kid:num->int16`; `kcv:num->int64`;
                   `kkm:num->int64`; `kcs:num->byte`; `kpk:num->int16`;
                   `kslot:num->int64`; `(ck0:int64,ckm0:int64,ckc0:int64)`;
                   `es:(int16#byte list)list`; `vk:bool list`; `bk:bool`;
                   `i:num`] S2N_HVCK_KEM_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[S2N_KEY_SHARE_KEM_STEP_GCC13_O2_EQ] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nk < 256` ASSUME_TAC THENL
   [UNDISCH_TAC `nk <= 4` THEN ARITH_TAC; ALL_TAC];;

let s2n_hvck_kst1_th asl =
  snd(find (fun (_,th) ->
    let c = concl th in
    is_forall c && is_eq(snd(dest_forall c)) &&
    (try fst(dest_const(fst(strip_comb(lhs(snd(dest_forall c)))))) =
         "s2n_key_share_kem_gcc13_O2"
     with Failure _ -> false)) asl);;

(* INV (i + 1) with the verdict F for the hybrid groups (no parse): the     *)
(* resources of B2                                                          *)
let S2N_HVCK_INVF_TAC =
  W(fun (asl,w) ->
    S2N_HVCK_EXPOST_TAC
     [`APPEND (vc:bool list) [bc]`; `APPEND (vk:bool list) [F]`; `hh:H`;
      `mm2:num`; `cb1:num`; `cb2:num`; `cb3:num`; `ce2:int64`; `kce:int64`]
     [s2n_hvck_kst1_th asl; S2N_HVCK_LENGTH_SNOC; S2N_HVCK_VER_STEP]);;

let S2N_HVCK_BIT01 = prove
 (`(bit 0 (word_zx(word 1:int64):int32) <=> T) /\
   (bit 0 (word_zx(word 0:int64):int32) <=> F)`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let s2n_hvck_zx8nk =
  MP (SPEC `nk:num` S2N_HVCK_ZX8) (ASSUME `nk < 256`);;

(* The loop over the hybrid groups: at 0x413cc with the index j *)
let s2n_hvck_kem_base =
  s2n_hvck_common @ s2n_hvck_loop_regs @ s2n_hvck_iter @
  s2n_hvck_held2 @
  tl(s2n_hvck_kept "i") @ s2n_hvck_share @
  ["((!j. j < nc ==> ~((cid:num->int16) j = " ^ s2n_hvck_g "i" ^ ")) " ^
   "==> read (memory :> bytes32 (word_add stackpointer (word 3480))) s = " ^
   "word 0)";
   "read (memory :> bytes64 (word_add stackpointer (word 3424))) s = kp";
   "read X28 s = word_zx (" ^ s2n_hvck_g "i" ^ ")"];;

let s2n_hvck_K =
  s2n_hvck_inv "j"
   (s2n_hvck_kem_base @
    ["read X0 s = kp"; "read X25 s = word j"; s2n_hvck_tables_tm;
     s2n_hvck_hkeep_tm "hh"]);;

let s2n_hvck_wpK = s2n_hvck_wp 0x413cc s2n_hvck_K;;

let s2n_hvck_kemp_tac = s2n_hvck_sim
  S2N_CONNECTION_GET_KEM_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `read X1 s`; `config:int64`; `override:int64`;
   `cpolicy:int64`; `kp:int64`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_hvck_pq_tac = s2n_hvck_sim
  S2N_PQ_IS_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`pc:num`; `read X30 s`];;

let s2n_hvck_kem0_subs =
  [layout "s2n_connection_get_kem_preferences", s2n_hvck_kemp_tac;
   layout "s2n_pq_is_enabled", s2n_hvck_pq_tac];;

let s2n_hvck_kem_thss =
  [[S2N_HVCK_CMP16]; [VAL_EQ_0; WORD_SUB_EQ_0; S2N_HVCK_BIT01];
   [s2n_hvck_zx8nk]; [NOCARRY_WORD_SUB; s2n_hvck_zx8nk]];;

(* The facts of the tables at the index jt (a term) of the hybrid groups,  *)
(* and the separation of the fields read from the frame                    *)
let S2N_HVCK_INST_KGT_TAC jt lth =
  FIRST_ASSUM(fun th ->
    if s2n_hvck_is_tables (concl th) &&
       free_in `s0:armstate` (concl th) then
     let th' = CONJUNCT2(REWRITE_RULE[s2n_hvck_tables] th) in
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[WORD_ADD_0]
        (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC jt th') lth))))
    else failwith "S2N_HVCK_INST_KGT_TAC") THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && free_in `kg:num->int64` (concl th) &&
       free_in `garr:int64` (concl th) && free_in `kcs:num->byte` (concl th) &&
       not(free_in `read:(armstate,int64)component->armstate->int64`
             (concl th))
    then STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
           (REWRITE_RULE[ALL] (MP (SPEC jt th) lth)))
    else failwith "S2N_HVCK_INST_KGT_TAC 2") THEN
  S2N_HVCK_SEP_TAC
   [mk_binop `word_add:int64->int64->int64` (mk_comb(`kg:num->int64`,jt))
      `word 8:int64`,2;
    mk_binop `word_add:int64->int64->int64` (mk_comb(`kg:num->int64`,jt))
      `word 16:int64`,16;
    mk_binop `word_add:int64->int64->int64` (mk_comb(`kg:num->int64`,jt))
      `word 32:int64`,1];;

let S2N_HVCK_INST_KG_TAC j lth =
  S2N_HVCK_INST_KGT_TAC (mk_small_numeral j) lth;;

(* Under ~(kcv j = 0) /\ ~(kkm j = 0): the facts of the KEM and the curve *)
let S2N_HVCK_KEMCV_TAC jt =
  let c1 = mk_neg(mk_eq(mk_comb(`kcv:num->int64`,jt),`word 0:int64`))
  and c2 = mk_neg(mk_eq(mk_comb(`kkm:num->int64`,jt),`word 0:int64`)) in
  let hyp = mk_conj(c1,c2) in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = hyp
    then STRIP_ASSUME_TAC(REWRITE_RULE[ALL]
           (MP th (CONJ (ASSUME c1) (ASSUME c2))))
    else failwith "")) THEN
  S2N_HVCK_SEP_TAC
   [mk_binop `word_add:int64->int64->int64` (mk_comb(`kkm:num->int64`,jt))
      `word 8:int64`,4;
    mk_binop `word_add:int64->int64->int64` (mk_comb(`kkm:num->int64`,jt))
      `word 14:int64`,2;
    mk_binop `word_add:int64->int64->int64` (mk_comb(`kcv:num->int64`,jt))
      `word 16:int64`,1];;

let s2n_hvck_kga_tac jt = s2n_hvck_sim
  S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  (map (fun t -> subst [jt,`j:num`] t)
    [`(kg:num->int64) j`; `(kcv:num->int64) j`; `(kkm:num->int64) j`;
     `(knid:num->int32) j`; `pc:num`; `read X30 s`; `read SP s`]);;

let s2n_hvck_kem_run jt =
  S2N_HVCK_RUNSUB_TAC
   [layout "s2n_kem_group_is_available", s2n_hvck_kga_tac jt]
   [0x414d0; 0x413cc; 0x41400] s2n_hvck_kem_thss;;

(* An iteration at the numeral index j that does not stop *)
let S2N_HVCK_KEM_ITER_TAC j =
  let jt = mk_small_numeral j and j1 = mk_small_numeral (j + 1) in
  let sub t = subst [jt,`j:num`] t in
  let path = ARM_STEPS_TAC s2n_hvck_ex [1] THEN s2n_hvck_kem_run jt THEN
             S2N_FINAL_TAC in
  S2N_HVCK_C0_TAC THEN S2N_HVCK_KEEP_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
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
  S2N_HVCK_INST_KG_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nk:num`)) THEN
  ASM_CASES_TAC (sub `(kcv:num->int64) j = word 0`) THENL
   [path;
    ASM_CASES_TAC (sub `(kkm:num->int64) j = word 0`) THENL
     [path;
      S2N_HVCK_KEMCV_TAC jt THEN
      ASM_CASES_TAC (sub `(knid:num->int32) j = word 0`) THENL
       [path;
        SUBGOAL_THEN (sub `(kav:num->bool) j`) ASSUME_TAC THENL
         [EXPAND_TAC "kav" THEN BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(fun th -> if is_neg(concl th) &&
            is_conj(dest_neg(concl th)) &&
            lhand(dest_neg(concl th)) = sub `(kav:num->bool) j`
          then MAP_EVERY ASSUME_TAC
                (CONJUNCTS(REWRITE_RULE[DE_MORGAN_THM;
                   ASSUME(sub `(kav:num->bool) j`)] th))
          else failwith "") THEN
        ASM_CASES_TAC (sub `(kslot:num->int64) j = word 0`) THENL
         [path;
          FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN path]]]];;

let s2n_hvck_M2 =
  s2n_hvck_q
   (s2n_hvck_kem_base @
    ["read X27 s = (kg:num->int64) m2";
     "read X3 s = word_add conn (word 768)";
     "read X25 s = word m2"; s2n_hvck_tables_tm;
     s2n_hvck_hkeep_tm "hh"]);;

(* kav j: the four facts of the availability *)
let S2N_HVCK_KA_TAC jt =
  FIRST_ASSUM(fun th -> if concl th = mk_comb(`kav:num->bool`,jt) then
    MP_TAC th else failwith "S2N_HVCK_KA_TAC") THEN
  EXPAND_TAC "kav" THEN BETA_TAC THEN STRIP_TAC;;

let s2n_hvck_fstkst =
  mk_comb(`FST:int64#int64#int64->int64`,s2n_hvck_ksti);;

(* The search stops at the group kept, at the numeral index j *)
let S2N_HVCK_KEM_STOP_TAC j =
  let jt = mk_small_numeral j in
  S2N_HVCK_C0_TAC THEN S2N_HVCK_INVF_TAC THEN
  S2N_HVCK_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = mk_eq(mk_comb(`kg:num->int64`,jt),s2n_hvck_fstkst))) THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_HVCK_INST_KG_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nk:num`)) THEN
  S2N_HVCK_KA_TAC jt THEN S2N_HVCK_KEMCV_TAC jt THEN
  ARM_STEPS_TAC s2n_hvck_ex [1] THEN s2n_hvck_kem_run jt THEN
  S2N_FINAL_TAC;;

(* The search finds the group with the code at the numeral index j *)
let S2N_HVCK_KEM_MATCH_TAC j =
  let jt = mk_small_numeral j in
  S2N_HVCK_C0_TAC THEN S2N_HVCK_KEEP_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_HVCK_INST_KG_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt `nk:num`)) THEN
  S2N_HVCK_KA_TAC jt THEN S2N_HVCK_KEMCV_TAC jt THEN
  ARM_STEPS_TAC s2n_hvck_ex [1] THEN s2n_hvck_kem_run jt THEN
  S2N_FINAL_TAC;;

(* No group: the last iteration, at nk - 1 = j *)
let S2N_HVCK_KEM_NOMATCH_TAC n =
  let j = n - 1 in
  let jt = mk_small_numeral j and nt = mk_small_numeral n in
  let sub t = subst [jt,`j:num`] t in
  let path = ARM_STEPS_TAC s2n_hvck_ex [1] THEN s2n_hvck_kem_run jt THEN
             S2N_FINAL_TAC in
  S2N_HVCK_C0_TAC THEN S2N_HVCK_INVF_TAC THEN
  S2N_HVCK_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` jt nt) ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      free_in `kslot:num->int64` (concl th) &&
      free_in `kav:num->bool` (concl th) &&
      not(free_in `read:(armstate,int64)component->armstate->int64`
            (concl th)) &&
      not(free_in `m2:num` (concl th))
    then ASSUME_TAC(BETA_RULE(MP (SPEC jt th)
           (ASSUME(mk_binop `(<):num->num->bool` jt nt))))
    else failwith "KEM NOMATCH") THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_HVCK_INST_KG_TAC j
   (ASSUME(mk_binop `(<):num->num->bool` jt nt)) THEN
  ASM_CASES_TAC (sub `(kcv:num->int64) j = word 0`) THENL
   [path;
    ASM_CASES_TAC (sub `(kkm:num->int64) j = word 0`) THENL
     [path;
      S2N_HVCK_KEMCV_TAC jt THEN
      ASM_CASES_TAC (sub `(knid:num->int32) j = word 0`) THENL
       [path;
        SUBGOAL_THEN (sub `(kav:num->bool) j`) ASSUME_TAC THENL
         [EXPAND_TAC "kav" THEN BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(fun th -> if is_neg(concl th) &&
            is_conj(dest_neg(concl th)) &&
            lhand(dest_neg(concl th)) = sub `(kav:num->bool) j`
          then MAP_EVERY ASSUME_TAC
                (CONJUNCTS(REWRITE_RULE[DE_MORGAN_THM;
                   ASSUME(sub `(kav:num->bool) j`)] th))
          else failwith "") THEN
        ASM_CASES_TAC (sub `(kslot:num->int64) j = word 0`) THENL
         [path;
          FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN path]]]];;

let S2N_HVCK_KEM_FINAL_TAC parse_tac =
  ASM_CASES_TAC `m2 < nk` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `m2 < nk`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `m2 < 4` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m2 < nk`; `nk <= 4`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC (mk_eq(`(kg:num->int64) m2`,s2n_hvck_fstkst)) THENL
     [S2N_HVCK_NUM_SPLIT_TAC `m2:num` 4 THENL
       (map S2N_HVCK_KEM_STOP_TAC (0--3));
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
        free_in `m2:num` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      S2N_HVCK_SEQUENCE_TAC `pc + 0x41400` s2n_hvck_M2 THEN
      CONJ_TAC THENL
       [S2N_HVCK_NUM_SPLIT_TAC `m2:num` 4 THENL
         (map S2N_HVCK_KEM_MATCH_TAC (0--3));
        parse_tac]];
    SUBGOAL_THEN `m2:num = nk` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m2 <= nk`; `~(m2 < nk)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN
    SUBGOAL_THEN `nk = 1 \/ nk = 2 \/ nk = 3 \/ nk = 4` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`nk <= 4`; `~(nk = 0)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
     (map S2N_HVCK_KEM_NOMATCH_TAC (1--4))];;

let S2N_HVCK_JOIN_INJ = prove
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

let S2N_HVCK_BYTES128_64 = prove
 (`!(a:int64) s h l.
     read (memory :> bytes128 a) s = word_join (h:int64) (l:int64)
     ==> read (memory :> bytes64 a) s = l /\
         read (memory :> bytes64 (word_add a (word 8))) s = h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HVCK_JOIN_INJ) THEN
  MESON_TAC[]);;

let S2N_HVCK_CMP_SUM16 = prove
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

let S2N_HVCK_SP_TOP = prove
 (`!sp:int64 k n. 3600 <= val(word_add sp (word 3600)) /\ k + n <= 3600
                  ==> val(word_add sp (word k)) + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ 3600 MOD 2 EXP 64 = 3600`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `k + n <= 3600` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + 3600 < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + k) MOD 2 EXP 64 = val sp + k`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MAP_EVERY UNDISCH_TAC
       [`val(sp:int64) + 3600 < 2 EXP 64`; `k + n <= 3600`]
      THEN ARITH_TAC;
      MAP_EVERY UNDISCH_TAC
       [`val(sp:int64) + 3600 < 2 EXP 64`; `k + n <= 3600`]
      THEN ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `3600 <= (val(sp:int64) + 3600) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + 3600) MOD 2 EXP 64 = (val sp + 3600) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    MAP_EVERY UNDISCH_TAC [`~(val(sp:int64) + 3600 < 2 EXP 64)`;
                           `val(sp:int64) < 2 EXP 64`] THEN ARITH_TAC;
    MAP_EVERY UNDISCH_TAC [`val(sp:int64) < 2 EXP 64`] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The shares of a hybrid group (from 0x41400, the group m2 matched).        *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_kmi = `(kkm:num->int64) m2`
and s2n_hvck_kcvi = `(kcv:num->int64) m2`;;

let s2n_hvck_cs = `val((kcs:num->byte) m2)`
and s2n_hvck_pk = `val((kpk:num->int16) m2)`;;

let s2n_hvck_kparse_thss =
  [[MP (SPECL [`LENGTH(SND(EL i (es:(int16#byte list)list)))`;
               `(kcs:num->byte) m2`; `(kpk:num->int16) m2`]
          S2N_HVCK_CMP_SUM16)
       (CONJ (ASSUME `LENGTH(SND(EL i (es:(int16#byte list)list))) < 65536`)
             (ASSUME `val((kcs:num->byte) m2) + val((kpk:num->int16) m2) <
                      65536`))];
   [S2N_HVCK_CMP16]; [VAL_EQ_0; WORD_SUB_EQ_0; S2N_HVCK_BIT01];
   [s2n_hvck_zx8nk];
   [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH_RULE `0 < 32`;
    ARITH_RULE `0 < 64`]];;

(* The facts at s0 of a path from 0x41400 *)
let S2N_HVCK_KPATH_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HVCK_ENTRY_FACTS_TAC "s0" `i:num` `cur:int32` THEN
  S2N_HVCK_INST_KGT_TAC `m2:num` (ASSUME `m2 < nk`) THEN
  S2N_HVCK_KA_TAC `m2:num` THEN S2N_HVCK_KEMCV_TAC `m2:num` THEN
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

let S2N_HVCK_KPARSE_PRE_TAC =
  SUBGOAL_THEN (mk_forall(`j:num`,mk_imp(`j < nc`,
      mk_neg(mk_eq(`(cid:num->int16) j`,s2n_hvck_gi))))) ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if concl th =
        mk_eq(`(kid:num->int16) m2`,s2n_hvck_gi)
      then SUBST1_TAC(SYM th) else failwith "") THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        free_in `kid:num->int16` (concl th) &&
        free_in `cid:num->int16` (concl th) then MATCH_MP_TAC th
      else failwith "") THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_HVCK_DATA_NZ_TAC;;

let S2N_HVCK_KMISMATCH_TAC =
  S2N_HVCK_KPATH_INIT_TAC THEN
  ARM_STEPS_TAC s2n_hvck_ex [1] THEN
  S2N_HVCK_RUNSUB_TAC [] [0x414d0] s2n_hvck_kparse_thss THEN
  S2N_FINAL_TAC;;

(* The bytes of a part of the share: SUB_LIST(off,len) k at data + off *)
let S2N_HVCK_SUBK_TAC off len =
  let lenk = mk_comb(`LENGTH:byte list->num`,s2n_hvck_ki) in
  let addr = `word_add bdata (word(val(cur:int32) + 4)):int64` in
  let eqn = mk_eq(lenk,mk_binop `(+):num->num->num` s2n_hvck_cs
                     s2n_hvck_pk) in
  W(fun (_,w) -> let st = rand w in
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && rand c = s2n_hvck_ki && free_in st c then
      MP_TAC(SPECL [addr; lenk; s2n_hvck_ki; off; len; st]
               S2N_HVCK_BYTELIST_SUB) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ACCEPT_TAC th;
          (UNDISCH_TAC eqn ORELSE UNDISCH_TAC(mk_eq(rhs eqn,lhs eqn))) THEN
          ARITH_TAC];
        REWRITE_TAC[WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                    ADD_CLAUSES] THEN
        DISCH_TAC]
    else failwith "S2N_HVCK_SUBK_TAC"));;

let S2N_HVCK_BYTES128_64_0 = prove
 (`!(a:int64) s.
     read (memory :> bytes128 a) s = word 0
     ==> read (memory :> bytes64 a) s = word 0 /\
         read (memory :> bytes64 (word_add a (word 8))) s = word 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HVCK_BYTES128_64 THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[word_join; VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES]);;

let s2n_hvck_addr_conv =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

(* bytes128 at a as the join of the two bytes64 facts at the current state *)
let S2N_HVCK_B128_TAC a =
  W(fun (asl,w) ->
    let s = rand w in
    let th = ISPECL [`memory:(armstate,int64->byte)component`; a; s]
               (el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)) in
    MP_TAC(CONV_RULE s2n_hvck_addr_conv th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

(* The two bytes64 halves of a bytes128 fact at a, at the current state *)
let S2N_HVCK_B64_TAC a =
  W(fun (asl,w) ->
    let s = rand w in
    let l = vsubst [s,`s:armstate`]
              (subst [a,`aa:int64`] `read (memory :> bytes128 aa) s`) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                      asl) in
    let th2 = if rhs(concl th) = `word 0:int128`
              then MATCH_MP S2N_HVCK_BYTES128_64_0 th
              else MATCH_MP S2N_HVCK_BYTES128_64 th in
    STRIP_ASSUME_TAC(CONV_RULE s2n_hvck_addr_conv th2));;

let s2n_hvck_lenk = mk_comb(`LENGTH:byte list->num`,s2n_hvck_ki);;

let s2n_hvck_sub_tm off len =
  list_mk_comb(`SUB_LIST:num#num->byte list->byte list`,
               [mk_pair(off,len); s2n_hvck_ki]);;

(* The facts for the callees of a path: the parts of the share read, the  *)
(* values of the cursors, and the bounds                                  *)
let S2N_HVCK_KFACTS_TAC parts =
  MAP_EVERY (fun (off,len) -> S2N_HVCK_SUBK_TAC off len) parts THEN
  MAP_EVERY (fun v ->
    SUBGOAL_THEN
     (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,v)),v))
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `(kcs:num->byte) m2` VAL_BOUND) THEN
      MP_TAC(ISPEC `(kpk:num->int16) m2` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_8; DIMINDEX_16] THEN ARITH_TAC;
      ALL_TAC]) [s2n_hvck_cs; s2n_hvck_pk] THEN
  MAP_EVERY (fun t ->
    SUBGOAL_THEN t ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        mk_eq(mk_binop `(+):num->num->num` s2n_hvck_cs s2n_hvck_pk,
              s2n_hvck_lenk))) THEN ARITH_TAC;
      ALL_TAC])
   [mk_binop `(<=):num->num->bool`
      (mk_binop `(+):num->num->num` `0` s2n_hvck_pk) s2n_hvck_lenk;
    mk_binop `(<=):num->num->bool`
      (mk_binop `(+):num->num->num` `0` s2n_hvck_cs) s2n_hvck_lenk;
    mk_binop `(<=):num->num->bool`
      (mk_binop `(+):num->num->num` s2n_hvck_pk s2n_hvck_cs)
      s2n_hvck_lenk;
    mk_binop `(<=):num->num->bool`
      (mk_binop `(+):num->num->num` s2n_hvck_cs s2n_hvck_pk)
      s2n_hvck_lenk] THEN
  ASSUME_TAC(SPEC s2n_hvck_lenk LE_REFL) THEN
  SUBGOAL_THEN `~(word_add conn (word 768):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_ADD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `3496`; `104`] S2N_HVCK_SP_TOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC];;

let s2n_hvck_pcoff g =
  let (asl,w) = g in
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = pct) asl))) in
  match v with
    Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
      when is_numeral n -> dest_small_numeral n
  | _ -> -1;;

(* The separation of the parts of the share from the frame *)
let S2N_HVCK_KSEP_TAC parts =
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
       [MATCH_MP_TAC S2N_HVCK_NONOVERLAPPING_SUB THEN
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
            mk_eq(mk_binop `(+):num->num->num` s2n_hvck_cs s2n_hvck_pk,
                  s2n_hvck_lenk)] THEN
          ARITH_TAC];
        ALL_TAC])
     [`conn:int64,4280`; `stackpointer:int64,3600`; `tlsb:int64,36`;
      `ka:int64,kl:num`]) parts;;

(* ------------------------------------------------------------------------- *)
(* The back edge of the main loop (more entries follow the entry i).         *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_BACK_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN S2N_HVCK_EXPRE_TAC THEN
  S2N_HVCK_C0_TAC THEN
  S2N_HVCK_EXPOST_TAC
   [`vc:bool list`; `vk:bool list`; `hh:H`; `mm:num`; `cb1:num`; `cb2:num`;
    `cb3:num`; `ce:int64`; `kce:int64`] [] THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`;
                `i:num`] S2N_HVCK_ENTRY_BYTES) THEN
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
  S2N_HVCK_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC s2n_hvck_ex (1--3) THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
  S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The exit of the main loop: after the last well-formed entry, either the   *)
(* end of the vector (the HelloRetryRequest checks) or a malformed rest t.   *)
(* ------------------------------------------------------------------------- *)

let s2n_hvck_cck =
  parse_term("s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc0 " ^
             "(s2n_key_share_zip_gcc13_O2 (es:(int16#byte list)list) " ^
             "(vc:bool list))");;

let s2n_hvck_fstkstk =
  parse_term("FST(s2n_key_share_kem_gcc13_O2 (word (pc + 1017488)) nk kg " ^
             "kav kid kcv kkm kcs kpk kslot (ck0,ckm0,ckc0) " ^
             "(s2n_key_share_zip_gcc13_O2 (es:(int16#byte list)list) " ^
             "(vk:bool list)))");;

let S2N_HVCK_EXIT_FACTS_TAC =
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
let S2N_HVCK_HRR_REST_TAC ck cc (path:tactic) =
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

let s2n_hvck_hrr_cond =
  `33 < val (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv) /\
   bit 4 (htype:int32)`;;

let S2N_HVCK_EXIT_PATH_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC s2n_hvck_ex (1--3) THEN
  TRY(S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; WORD_SUB_REFL;
                 VAL_WORD_0]) THEN
  S2N_RUN_TAC (s2n_hvck_ex, s2n_hvck_hrr_subs) THEN S2N_FINAL_TAC;;

let S2N_HVCK_EXIT_END_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `t:byte list = []`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH; ADD_CLAUSES]) THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ; WORD_VAL] THEN
  REWRITE_TAC[S2N_HVCK_UNWIND2] THEN
  S2N_HVCK_EXPOST_TAC [`vc:bool list`; `vk:bool list`]
   [S2N_HVCK_VER_ALL] THEN
  RULE_ASSUM_TAC(fun th ->
    match strip_comb(concl th) with
      Const("s2n_hvck_key",_),_ -> REWRITE_RULE[SUB_LIST_LENGTH] th
    | _ -> th) THEN
  S2N_HVCK_CLAUSE_TAC THEN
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
   [ASM_CASES_TAC s2n_hvck_hrr_cond THEN
    S2N_HVCK_HRR_REST_TAC s2n_hvck_fstkstk s2n_hvck_cck
      S2N_HVCK_EXIT_PATH_TAC;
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
    ASM_CASES_TAC s2n_hvck_hrr_cond THEN ASM_REWRITE_TAC[] THENL
     [S2N_HVCK_EXIT_PATH_TAC;
      S2N_HVCK_HRR_REST_TAC s2n_hvck_fstkstk s2n_hvck_cck
        S2N_HVCK_EXIT_PATH_TAC]];;

(* The malformed rest t: the read of its group or length fails, or the     *)
(* key_exchange is longer than the bytes left                              *)
let s2n_hvck_curk =
  `word(val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list))):int32`;;

let S2N_HVCK_EXIT_REST_TAC =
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
  ABBREV_TAC (mk_eq(`curk:int32`,s2n_hvck_curk)) THEN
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
let S2N_HVCK_EXIT_REST_MEM_TAC bounds =
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `l:byte list` &&
                           free_in `s0:armstate` (concl th)
    then MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`; `l:byte list`;
                       `es:(int16#byte list)list`; `t:byte list`;
                       `s0:armstate`] S2N_HVCK_REST_MEM)
    else failwith "S2N_HVCK_EXIT_REST_MEM_TAC") THEN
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

let s2n_hvck_back3_tac =
  ARM_STEPS_TAC s2n_hvck_ex (1--3) THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
  ARM_STEPS_TAC s2n_hvck_ex (4--6);;

let S2N_HVCK_EXIT_REST_PATHS_TAC =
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
    s2n_hvck_back3_tac THEN
    s2n_hvck_rd_any s2n_hvck_u1 `curk:int32` 7 THEN
    S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add curk (word 2):int32) = val curk + 2 /\
                ~(val(wc:int32) < val(curk:int32) + 2) /\
                val(curk:int32) + 2 <= val(wc:int32)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HVCK_VAL_ADD_LE THEN EXISTS_TAC `wc:int32`;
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
    S2N_HVCK_EXIT_REST_MEM_TAC [2] THEN
    s2n_hvck_back3_tac THEN
    s2n_hvck_rd s2n_hvck_u1 `curk:int32`
      `word_bytereverse(word(tls_num(SUB_LIST(0,2) t))):int16` 7 THEN
    ARM_STEPS_TAC s2n_hvck_ex (8--11) THEN
    s2n_hvck_rd_any s2n_hvck_u2 `word_add curk (word 2):int32` 12 THEN
    S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* 4 <= LENGTH t: the key_exchange is longer than the bytes left *)
  SUBGOAL_THEN `LENGTH(t:byte list) < 4 + tls_num(SUB_LIST(2,2) t)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      free_in `s2n_get_key_share_gcc13_O2` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_HVCK_ENTRY] THEN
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
      MATCH_MP_TAC S2N_HVCK_VAL_ADD_LE THEN EXISTS_TAC `wc:int32`;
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
      S2N_HVCK_VAL_SUB) THEN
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
  S2N_HVCK_EXIT_REST_MEM_TAC [2;4] THEN
  s2n_hvck_back3_tac THEN
  s2n_hvck_rd s2n_hvck_u1 `curk:int32`
    `word_bytereverse(word(tls_num(SUB_LIST(0,2) t))):int16` 7 THEN
  ARM_STEPS_TAC s2n_hvck_ex (8--11) THEN
  s2n_hvck_rd s2n_hvck_u2 `word_add curk (word 2):int32`
    `word_bytereverse(word(tls_num(SUB_LIST(2,2) t))):int16` 12 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
  ARM_STEPS_TAC s2n_hvck_ex (13--18) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; NOCARRY_WORD_SUB;
    MP (SPEC `tls_num(SUB_LIST(2,2) (t:byte list))` S2N_HVCK_ZX16)
       (ASSUME `tls_num(SUB_LIST(2,2) (t:byte list)) < 65536`)] THEN
  S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The cases before the entries: NULL pointers, fewer than 2 bytes, a length *)
(* of the vector other than the bytes left.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The resources in the postcondition: S2N_HVCK_RESPOST_TAC ws               *)
(* instantiates the existential of the resources (the state h' of the        *)
(* allocator, AWS-LC's region, the client's blobs and keys) with ws, the     *)
(* state of the allocator and the caller's blocks as the conjunct hkeep      *)
(* (which the frame keeps), and the pure facts from the assumptions.         *)
(* S2N_HVCK_HKEEP_SETUP_TAC lab lt proves "lab": the frame of the goal       *)
(* keeps hkeep, as it keeps the memory apart from the regions lt.            *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_HKEEP_EQ = prove
 (`!(heap_repr:H->armstate->bool) live h bl cont.
     (!x. MEM x bl ==> MEM x (live h))
     ==> !s. heap_repr h s /\
             ALL (\blk. read (memory :> bytes blk) s = cont blk) bl <=>
             s2n_hvck_hkeep heap_repr live h bl cont s`,
  REWRITE_TAC[s2n_hvck_hkeep] THEN MESON_TAC[]);;

let S2N_HVCK_RESPOST_TAC ws =
  W(fun (asl,w) ->
    let ensc,c = dest_comb w in
    let ensp,q = dest_comb ensc in
    let sv,body = dest_abs q in
    let cs = conjuncts body in
    let ex = find is_exists cs in
    let vs,b = strip_exists ex in
    let b1 = subst (zip ws vs) b in
    let bcs = conjuncts b1 in
    let is_heap t =
      match t with Comb(Comb(Var("heap_repr",_),_),_) -> true | _ -> false
    and is_allbl t =
      match t with Comb(Comb(Const("ALL",_),_),Var("bl",_)) -> true
                 | _ -> false in
    let bcs' = filter (fun t -> not(is_heap t) && not(is_allbl t) &&
                                vfree_in sv t) bcs in
    let hk = vsubst [sv,`s:armstate`]
               (parse_term(s2n_hvck_hkeep_tm "hres")) in
    let hk' = vsubst [hd ws,`hres:H`] hk in
    let cs' = flat(map (fun c -> if c = ex then bcs' @ [hk'] else [c]) cs) in
    let q' = mk_abs(sv,list_mk_conj cs') in
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q' THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[s2n_hvck_hkeep] THEN
      S2N_HVCK_POST_IMP_TAC vs ws [GSYM s2n_hvck_bk; S2N_HVCK_BK_REFL];
      ALL_TAC]);;

let S2N_HVCK_HKEEP_SETUP_GEN_TAC lab cf lt =
  W(fun (asl,w) ->
    let c = cf(rand w) in
    let flab = lab ^ "_frame" in
    S2N_HVCK_FRAME_TAC flab c lt THEN
    SUBGOAL_THEN
     (mk_comb(`ALL (\r. ALL (nonoverlapping r) (regions:(int64#num)list))`,
              lt)) ASSUME_TAC THENL
     [REWRITE_TAC[ALL] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        match concl th with
          Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),Var("regions",_)) -> true
        | _ -> false))) THEN
      REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    let hv = `hh:H` and sv = `s:armstate` and sv' = `s':armstate` in
    let ht h s = list_mk_comb(`s2n_hvck_hkeep:(H->armstate->bool)->
                                 (H->(int64#num)list)->H->(int64#num)list->
                                 (int64#num->num)->armstate->bool`,
                  [`heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                   h; `bl:(int64#num)list`; `cont:int64#num->num`; s]) in
    let tm = list_mk_forall([hv; sv; sv'],
      mk_imp(mk_conj(ht hv sv,list_mk_comb(c,[sv; sv'])),ht hv sv')) in
    SUBGOAL_THEN tm (LABEL_TAC lab) THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; lt;
        hv; `bl:(int64#num)list`; `cont:int64#num->num`; sv; sv']
       S2N_HVCK_HKEEP_FRAME) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN flab MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

let S2N_HVCK_HKEEP_SETUP_TAC lab lt =
  S2N_HVCK_HKEEP_SETUP_GEN_TAC lab I lt;;

(* The precondition and the NULL postcondition with hkeep in place of the   *)
(* state of the allocator and the caller's blocks                           *)
let S2N_HVCK_HKEEP_FOLD_TAC =
  W(fun (asl,w) ->
    let memth = snd(find (fun (_,th) ->
      match concl th with
        Comb(Const("!",_),Abs(Var("x",_),Comb(Comb(Const("==>",_),
          Comb(Comb(Const("MEM",_),_),Var("bl",_))),_))) -> true
      | _ -> false) asl) in
    let eqth = MP (ISPECL [`heap_repr:H->armstate->bool`;
                           `live:H->(int64#num)list`; `h:H`;
                           `bl:(int64#num)list`; `cont:int64#num->num`]
                     S2N_HVCK_HKEEP_EQ) memth in
    let pre_conv = RATOR_CONV(RATOR_CONV(RAND_CONV(ABS_CONV
                     (REWRITE_CONV[eqth]))))
    and post_conv = RATOR_CONV(RAND_CONV(ABS_CONV(REWRITE_CONV[eqth]))) in
    let conv c = if is_imp w then RAND_CONV c else c in
    CONV_TAC(conv pre_conv) THEN CONV_TAC(conv post_conv));;

let S2N_HVCK_INTRO_TAC =
  REWRITE_TAC[s2n_ks_recv_apart_gcc13_O2; s2n_ks_recv_gots_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `ep:int64`; `kp:int64`; `nc:num`;
    `carr:int64`; `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
    `cnid:num->int32`; `cslot:num->int64`; `nk:num`; `garr:int64`;
    `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`; `kkm:num->int64`;
    `knid:num->int32`; `kfirst:num->byte`; `kcs:num->byte`;
    `kcnid:num->int32`; `kpk:num->int16`; `kslot:num->int64`; `cc0:int64`;
    `ce0:int64`; `ck0:int64`; `ckm0:int64`; `ckc0:int64`; `kb1:num`;
    `kb2:num`; `kb3:num`; `kce0:int64`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `htype:int32`; `sm:int32`; `eds:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`;
    `m:num`; `h:H`; `bl:(int64#num)list`; `cont:int64#num->num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 3600 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `fm:int64`; `ff:int64`; `pnf:int64`; `stf:int64`;
    `s1f:int64`; `cnf:int64`; `pif:int64`; `scf:int64`; `pgf:int64`;
    `cff:int64`; `pff:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pt:num->byte list->byte list`; `ptv:num->byte list->bool`;
    `ssz:num->num`; `V:int16->byte list->bool`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] THEN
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
    let c2v,rest = CONJ_PAIR rest in
    let c3,rest = CONJ_PAIR rest in
    let c4,rest = CONJ_PAIR rest in
    let c5,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let cs = CONJUNCTS rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN ASSUME_TAC mmc THEN
    ASSUME_TAC c1 THEN ASSUME_TAC c2 THEN ASSUME_TAC c2v THEN
    ASSUME_TAC c3 THEN
    ASSUME_TAC c4 THEN ASSUME_TAC c5 THEN ASSUME_TAC model THEN
    MAP_EVERY ASSUME_TAC (butlast cs) THEN MP_TAC (last cs)) THEN
  S2N_HVCK_HKEEP_FOLD_TAC;;

let S2N_HVCK_NULL_FRAME =
  `[tlsb:int64,36; stackpointer:int64,3600]`;;

let S2N_HVCK_NULL_CONN_TAC =
  REPEAT(DISCH_THEN(K ALL_TAC)) THEN
  S2N_HVCK_C0_TAC THEN
  S2N_HVCK_HKEEP_SETUP_TAC "keepN" S2N_HVCK_NULL_FRAME THEN
  S2N_HVCK_KEEP_GEN_TAC "keepN" THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC;;

let S2N_HVCK_NULL_EXT_TAC =
  REPEAT(DISCH_THEN(K ALL_TAC)) THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_HVCK_C0_TAC THEN
  S2N_HVCK_HKEEP_SETUP_TAC "keepN" S2N_HVCK_NULL_FRAME THEN
  S2N_HVCK_KEEP_GEN_TAC "keepN" THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC;;

let S2N_HVCK_START_TAC =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `s2n_ks_recv_kex_gcc13_O2 (kv:num->int64->kex_obj option) (ko:num->K) m
      ce0 kce0 m ce0 kce0` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_KEX_INIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_hvck_key (kv:num->int64->kex_obj option)
      (pt:num->byte list->byte list) nc cp cid cnid cc0 ce0 [] cc0 m ce0`
  ASSUME_TAC THENL [REWRITE_TAC[S2N_HVCK_INIT]; ALL_TAC] THEN
  S2N_HVCK_HKEEP_SETUP_GEN_TAC "keepH0" s2n_hvck_drop_regions
    s2n_hvck_five THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(extension:int64) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64` ASSUME_TAC
  THENL
   [UNDISCH_TAC `val(bdata:int64) + val(bsize:int32) < 2 EXP 64` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `3418`] S2N_HVCK_SP_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  S2N_HVCK_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_HVCK_BYTELIST_LENGTH));;

(* The paths that leave the resources as they are: the frame without the   *)
(* allocator's regions, the resources at the start, and hkeep kept          *)
let S2N_HVCK_RES0_TAC =
  S2N_HVCK_C0_TAC THEN
  S2N_HVCK_RESPOST_TAC [`h:H`; `m:num`; `kb1:num`; `kb2:num`; `kb3:num`;
                           `ce0:int64`; `kce0:int64`] THEN
  S2N_HVCK_KEEP_GEN_TAC "keepH0";;

let S2N_HVCK_C1_PATH_TAC =
  S2N_HVCK_SP_FACTS_TAC [3420; 3422; 3424; 3432; 3456; 3496; 3504] THEN
  S2N_HVCK_RES0_TAC THEN S2N_HVCK_PRESERVED_TAC THEN
  S2N_HVCK_HEAD0_TAC ALL_TAC THEN
  ABBREV_TAC `cur = word_add rc (word 2):int32` THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = `val(cur:int32) = val(rc:int32) + 2`)) THEN
  S2N_HVCK_ENTRY_FACTS_TAC "s37" `0` `cur:int32` THEN
  S2N_HVCK_S1_TAC 37 `cur:int32` `FST(EL 0 (es:(int16#byte list)list))`
    `SND(EL 0 (es:(int16#byte list)list))` THEN
  S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC;;

let S2N_HVCK_SHORT_TAC =
  SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 2` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `LENGTH(l:byte list) < 2`] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_HVCK_RES0_TAC THEN S2N_HVCK_PRESERVED_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RUN_TAC (s2n_hvck_ex,
    [s2n_hvck_csub;
     layout "s2n_stuffer_read_uint16", s2n_hvck_ru16_0]) THEN
  S2N_FINAL_TAC;;

let S2N_HVCK_LEN_TAC =
  ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
  SUBGOAL_THEN `n < 65536` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC S2N_HVCK_LENGTH_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 2) /\ val rc + 2 <= val wc`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `~(LENGTH(l:byte list) < 2)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`rc:int32`; `wc:int32`; `n:num`] S2N_HVCK_LENGTH_TEST) THEN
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
    S2N_HVCK_RES0_TAC THEN
    S2N_HVCK_PRESERVED_TAC THEN S2N_HVCK_HEAD_TAC THEN
    S2N_PC_TAC[] THEN
    S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC];;

let S2N_HVCK_DECOMPOSE_TAC =
  MP_TAC(ISPEC `SUB_LIST(2,LENGTH l - 2) (l:byte list)`
    S2N_HVCK_DECOMPOSE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`es:(int16#byte list)list`; `t:byte list`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`]
    S2N_HVCK_SHARES) THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`]
    S2N_HVCK_OOD) THEN
  MP_TAC(SPECL [`l:byte list`; `es:(int16#byte list)list`; `t:byte list`]
    S2N_HVCK_FIRST) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC);;

(* ------------------------------------------------------------------------- *)
(* Case A: an empty vector.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_CASE_A_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TLS_LIST_CLAUSES; APPEND]) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ; option_DISTINCT] THEN
  REWRITE_TAC[S2N_HVCK_UNWIND2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[s2n_key_share_zip_gcc13_O2; s2n_key_share_curve_gcc13_O2;
              s2n_key_share_kem_gcc13_O2; LENGTH; ARITH_EQ; MAP] THEN
  S2N_HVCK_RES0_TAC THEN
  S2N_HVCK_EXPOST_TAC [`[]:bool list`; `[]:bool list`] [LENGTH] THEN
  S2N_HVCK_CLAUSE_TAC THEN
  S2N_HVCK_PRESERVED_TAC THEN
  S2N_HVCK_HRR_SPLIT_TAC `ck0:int64` `cc0:int64` s2n_hvck_pathA;;

(* ------------------------------------------------------------------------- *)
(* Case B: the first entry is malformed (the rest t of 1 to 3 bytes, or of a *)
(* key_exchange longer than the bytes left).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_CASE_B_TAC =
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
  S2N_HVCK_RES0_TAC THEN S2N_HVCK_PRESERVED_TAC THEN
  MP_TAC(SPECL [`rc:int32`; `wc:int32`; `2`] S2N_HVCK_VAL_ADD_LE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)` THEN
    ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub wc (word_add rc (word 2)):int32) = 0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`wc:int32`; `word_add rc (word 2):int32`]
      S2N_HVCK_VAL_SUB) THEN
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
  S2N_HVCK_SP_FACTS_TAC [3420; 3422; 3424; 3432; 3456; 3496; 3504] THEN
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
    S2N_HVCK_TO_HEAD_TAC THEN ARM_STEPS_TAC s2n_hvck_ex (38--40) THEN
    s2n_hvck_rd_any s2n_hvck_u1 `word_add rc (word 2):int32` 41 THEN
    S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add rc (word 4):int32) = val rc + 4` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_VAL_ADD_LE THEN EXISTS_TAC `wc:int32` THEN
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
    S2N_HVCK_HEAD0_TAC ALL_TAC THEN ARM_STEPS_TAC s2n_hvck_ex (38--40)
    THEN
    S2N_HVCK_REST_FACTS_TAC `[]:(int16#byte list)list` "s40" [2] THEN
    SUBGOAL_THEN `~(val(wc:int32) < (val(rc:int32) + 2) + 2)` ASSUME_TAC
    THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
        `2 <= LENGTH(t:byte list)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    s2n_hvck_rd s2n_hvck_u1 `word_add rc (word 2):int32`
      `word_bytereverse(word(tls_num(SUB_LIST(0,2) t))):int16` 41 THEN
    ARM_STEPS_TAC s2n_hvck_ex (42--45) THEN
    SUBGOAL_THEN
     `val(wc:int32) < (val(rc:int32) + 4) + 2 /\ val rc + 4 <= val wc`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
        `LENGTH(t:byte list) < 4`; `2 <= LENGTH(t:byte list)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    s2n_hvck_rd_any s2n_hvck_u2 `word_add rc (word 4):int32` 46 THEN
    S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC;
    SUBGOAL_THEN `LENGTH(t:byte list) < 4 + tls_num(SUB_LIST(2,2) t)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `s2n_get_key_share_gcc13_O2 t = NONE` THEN
      ONCE_REWRITE_TAC[S2N_HVCK_ENTRY] THEN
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
    S2N_HVCK_HEAD0_TAC ALL_TAC THEN ARM_STEPS_TAC s2n_hvck_ex (38--40)
    THEN
    S2N_HVCK_REST_FACTS_TAC `[]:(int16#byte list)list` "s40" [2;4] THEN
    s2n_hvck_rd s2n_hvck_u1 `word_add rc (word 2):int32`
      `word_bytereverse(word(tls_num(SUB_LIST(0,2) t))):int16` 41 THEN
    ARM_STEPS_TAC s2n_hvck_ex (42--45) THEN
    s2n_hvck_rd s2n_hvck_u2 `word_add rc (word 4):int32`
      `word_bytereverse(word(tls_num(SUB_LIST(2,2) t))):int16` 46 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
    ARM_STEPS_TAC s2n_hvck_ex (47--52) THEN
    SUBGOAL_THEN `tls_num(SUB_LIST(2,2) (t:byte list)) < 65536 /\
                  val(word_add rc (word 6):int32) = val rc + 6`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPEC `SUB_LIST(2,2) (t:byte list)` TLS_NUM_BOUND) THEN
        REWRITE_TAC[LENGTH_SUB_LIST] THEN
        UNDISCH_TAC `4 <= LENGTH(t:byte list)` THEN
        SIMP_TAC[ARITH_RULE `4 <= l ==> MIN 2 (l - 2) = 2`] THEN
        CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC S2N_HVCK_VAL_ADD_LE THEN EXISTS_TAC `wc:int32` THEN
        MAP_EVERY UNDISCH_TAC
         [`val(rc:int32) + 2 + LENGTH(t:byte list) = val(wc:int32)`;
          `4 <= LENGTH(t:byte list)`] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(tls_num(SUB_LIST(2,2) (t:byte list)) <=
                    val(word_sub wc (word_add rc (word 6)):int32))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`wc:int32`; `word_add rc (word 6):int32`]
        S2N_HVCK_VAL_SUB) THEN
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
      MP (SPEC `tls_num(SUB_LIST(2,2) (t:byte list))` S2N_HVCK_ZX16)
         (ASSUME `tls_num(SUB_LIST(2,2) (t:byte list)) < 65536`)] THEN
    S2N_RUN_TAC (s2n_hvck_ex, [s2n_hvck_csub]) THEN S2N_FINAL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Case C: the first entry is well-formed. The lookups of the preferences    *)
(* fail at the first entry (C1), or the main loop runs (C2).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_C_SETUP_TAC =
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < LENGTH(es:(int16#byte list)list)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(es:(int16#byte list)list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub wc (word_add rc (word 2)):int32) = 0) /\
                val(word_add rc (word 2):int32) = val rc + 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`rc:int32`; `wc:int32`; `2`] S2N_HVCK_VAL_ADD_LE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`wc:int32`; `word_add rc (word 2):int32`]
      S2N_HVCK_VAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `es:(int16#byte list)list` S2N_HVCK_COUNT) THEN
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
let S2N_HVCK_ENTRY_TAC =
  S2N_HVCK_C0_TAC THEN
  S2N_HVCK_EXPOST_TAC
   [`[]:bool list`; `[]:bool list`; `h:H`; `m:num`; `kb1:num`; `kb2:num`;
    `kb3:num`; `ce0:int64`; `kce0:int64`]
   [SUB_LIST_CLAUSES; LENGTH; s2n_key_share_zip_gcc13_O2;
    s2n_key_share_curve_gcc13_O2; s2n_key_share_kem_gcc13_O2;
    S2N_HVCK_VER_0; S2N_HVCK_BK_REFL] THEN
  S2N_HVCK_KEEP_TAC THEN
  S2N_HVCK_HEAD0_TAC (RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0])) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; TLS_LIST_CLAUSES; LENGTH; ADD_CLAUSES;
              s2n_key_share_zip_gcc13_O2;
              s2n_key_share_curve_gcc13_O2; s2n_key_share_kem_gcc13_O2] THEN
  ASM_REWRITE_TAC[WORD_ADD; WORD_VAL];;

(* The size of the share as a 16-bit word, from the 32-bit field *)
let S2N_HVCK_B16_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && lhs c =
       list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
         [`memory :> bytes32 (word_add stackpointer (word 3464))`; s])
    then ASSUME_TAC(MATCH_MP S2N_HVCK_BYTES32_16
           (CONJ th (ASSUME
             `LENGTH(SND(EL i (es:(int16#byte list)list))) < 65536`)))
    else failwith "S2N_HVCK_B16_TAC");;

(* The iterations of the search of the hybrid groups that do not stop *)
let S2N_HVCK_KEM_ITERS_TAC =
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
   (map S2N_HVCK_KEM_ITER_TAC (0--2));;

(* The shares of the matched hybrid group m2: the size mismatch, the curve *)
(* none (the KEM's share only), the KEM's share first, the curve's first  *)
(* The paths of the shares of a hybrid group, through the allocator         *)
let S2N_HVCK_HIDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_HVCK_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_HVCK_HFINAL_TAC sv =
  S2N_HVCK_HIDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_HVCK_HSTACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE)
  and lemma2 = prove
   (`!x:int64 a b. word_sub (word_add x (word(a + b))) (word b) =
                   word_add x (word a)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE)
  and lemma3 = prove
   (`!x:int64 a. word_sub (word_add x (word a)) (word a) = x`,
    CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),k))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k] lemma3 else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k] lemma2 in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_HVCK_HSNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_HVCK_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* ------------------------------------------------------------------------- *)
(* The hybrid shares through the heap. s2n_kem_recv_public_key allocates the *)
(* public key of the new parameters at sp + 3496; when the share is accepted *)
(* the client's parameters are freed and the new ones are copied over them   *)
(* and zeroed; at 0x414c4 the new parameters are freed. The paths from       *)
(* 0x41400 end at 0x414c4 with s2n_hvck_R (the verdict of the entry, the     *)
(* client's resources, and the public key blob and key of the new            *)
(* parameters still to be freed), and the free gives the invariant for       *)
(* i + 1. Lemmas about the blobs and the live blocks first.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_ALL_T = prove
 (`!l:(int64#num)list. ALL (\x. T) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL]);;

let S2N_HVCK_BL_KEEP = prove
 (`!(bl:(int64#num)list) L (s:armstate) s' (cont:int64#num->num).
     (!x. MEM x bl ==> MEM x L) /\
     ALL (\blk. read (memory :> bytes blk) s' =
                read (memory :> bytes blk) s) L /\
     ALL (\blk. read (memory :> bytes blk) s = cont blk) bl
     ==> ALL (\blk. read (memory :> bytes blk) s' = cont blk) bl`,
  REWRITE_TAC[GSYM ALL_MEM] THEN BETA_TAC THEN MESON_TAC[]);;

let S2N_HVCK_BL_LIVE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s bl.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (!x. MEM x bl ==> MEM x (live h))
     ==> ALL (\b. EX (contained b) regions) bl /\
         ALL (\x. ~(FST x = word 0)) bl /\
         ALL (\(p,n). ~(p = word 0)) (live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM; FORALL_PAIR_THM]) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV GEN_BETA_CONV)) THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
  ASM_MESON_TAC[]);;

let S2N_HVCK_BLOBV_DATA_0 = prove
 (`s2n_blobv_data 0 = word 0`,
  REWRITE_TAC[s2n_blobv_data] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HVCK_FREEABLE_0 = prove
 (`!l. s2n_blob_freeable l 0`,
  REWRITE_TAC[s2n_blob_freeable; s2n_blobv_data; s2n_blobv_size;
              s2n_blobv_alloc] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_HVCK_FREEABLE_MONO = prove
 (`!l l' v. s2n_blob_freeable l v /\ (!x. MEM x l ==> MEM x l')
            ==> s2n_blob_freeable l' v`,
  REWRITE_TAC[s2n_blob_freeable] THEN MESON_TAC[]);;

let S2N_HVCK_HEAP_MONO = prove
 (`!(live:H->(int64#num)list) h h' bl b1 b2 b3.
     s2n_ks_recv_heap_gcc13_O2 live h bl b1 b2 b3 /\
     (!x. MEM x (live h) ==> MEM x (live h'))
     ==> s2n_ks_recv_heap_gcc13_O2 live h' bl b1 b2 b3`,
  REWRITE_TAC[s2n_ks_recv_heap_gcc13_O2; ALL] THEN
  MESON_TAC[S2N_HVCK_FREEABLE_MONO]);;

let S2N_HVCK_MEM_FILTER = prove
 (`!(x:int64#num) l vs.
     MEM x (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data vs)) l) <=>
     MEM x l /\ ~MEM (FST x) (MAP s2n_blobv_data vs)`,
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
  MESON_TAC[]);;

let S2N_HVCK_DISTINCT_00 = prove
 (`!nb. s2n_blobs_distinct [nb; 0; 0]`,
  REWRITE_TAC[s2n_blobs_distinct; PAIRWISE; ALL; S2N_HVCK_BLOBV_DATA_0] THEN
  MESON_TAC[]);;

let S2N_HVCK_NOT_MEM_NB = prove
 (`!bl nb. ALL (\x:int64#num. ~(FST x = s2n_blobv_data nb)) bl /\
           ALL (\x:int64#num. ~(FST x = word 0)) bl
           ==> ALL (\x. ~MEM (FST x) (MAP s2n_blobv_data [nb; 0; 0])) bl`,
  REWRITE_TAC[GSYM ALL_MEM; MAP; MEM; S2N_HVCK_BLOBV_DATA_0] THEN
  BETA_TAC THEN MESON_TAC[]);;

let S2N_HVCK_FREEABLE_FRESH = prove
 (`!l v p. s2n_blob_freeable l v /\ ~(p = word 0) /\
           ALL (\(q:int64,m:num). ~(q = p)) l
           ==> ~(p = s2n_blobv_data v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_freeable] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_HVCK_ALL_MEM_MP = prove
 (`!(P:A->bool) l x. ALL P l /\ MEM x l ==> P x`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_HVCK_LIVE_FRESH = prove
 (`!(bl:(int64#num)list) l p.
     (!x. MEM x bl ==> MEM x l) /\ ALL (\(q,m). ~(q = p)) l /\
     ALL (\(q,n). ~(q = word 0)) l
     ==> ALL (\x. ~(FST x = p)) bl /\ ALL (\x. ~(FST x = word 0)) bl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
  MESON_TAC[]);;

let S2N_HVCK_LIVE_NZ = prove
 (`!(bl:(int64#num)list) l.
     (!x. MEM x bl ==> MEM x l) /\ ALL (\(q,n). ~(q = word 0)) l
     ==> ALL (\x. ~(FST x = word 0)) bl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
  MESON_TAC[]);;

(* The client's parameters after an accepted share: the new public key     *)
(* blob nb (the block (p,n) that s2n_kem_recv_public_key allocated, after   *)
(* which the client's blobs b1, b2, b3 were freed) and two empty blobs      *)
let S2N_HVCK_HEAP_ACCEPT = prove
 (`!(live:H->(int64#num)list) hh h1 h2 bl b1 b2 b3 nb p n.
     s2n_ks_recv_heap_gcc13_O2 live hh bl b1 b2 b3 /\
     ALL (\(q,n). ~(q = word 0)) (live hh) /\
     ~(p = word 0) /\ ALL (\(q,m). ~(q = p)) (live hh) /\
     live h1 = CONS (p,n) (live hh) /\
     live h2 = FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [b1; b2; b3]))
                      (live h1) /\
     s2n_blobv_data nb = p /\ bit 0 (s2n_blobv_flags nb) /\
     ~(s2n_blobv_alloc nb = word 0) /\ val(s2n_blobv_alloc nb) = n /\
     val(s2n_blobv_size nb) <= val(s2n_blobv_alloc nb)
     ==> s2n_ks_recv_heap_gcc13_O2 live h2 bl nb 0 0 /\
         (!x. MEM x bl ==> MEM x (live h2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_ks_recv_heap_gcc13_O2; ALL] o
    check (fun th -> concl th =
      `s2n_ks_recv_heap_gcc13_O2 (live:H->(int64#num)list) hh bl b1 b2 b3`))
  THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `!x:int64#num. MEM x (live(h2:H)) <=>
                  MEM x (live(h1:H)) /\
                  ~MEM (FST x) (MAP s2n_blobv_data [b1; b2; b3])`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[S2N_HVCK_MEM_FILTER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bl:(int64#num)list`; `live(hh:H):(int64#num)list`;
                 `p:int64`] S2N_HVCK_LIVE_FRESH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!x:int64#num. MEM x bl ==> MEM x (live(h2:H))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      is_iff(snd(dest_forall(concl th))) then
      REWRITE_TAC[th] THEN ASSUME_TAC th else failwith "") THEN
    ASM_REWRITE_TAC[MEM] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN UNDISCH_TAC `MEM (x:int64#num) bl` THEN
      SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`\x:int64#num. ~MEM (FST x) (MAP s2n_blobv_data [b1; b2; b3])`;
        `bl:(int64#num)list`; `x:int64#num`] S2N_HVCK_ALL_MEM_MP) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[MAP; MEM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_ks_recv_heap_gcc13_O2; ALL; S2N_HVCK_FREEABLE_0;
                  S2N_HVCK_DISTINCT_00] THEN
  CONJ_TAC THENL
   [MAP_EVERY (fun b -> MP_TAC(ISPECL [`live(hh:H):(int64#num)list`; b;
                                       `p:int64`] S2N_HVCK_FREEABLE_FRESH))
      [`b1:num`; `b2:num`; `b3:num`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[s2n_blob_freeable; S2N_HVCK_MEM_FILTER] THEN
    ASM_REWRITE_TAC[MEM; MAP; FST];
    MATCH_MP_TAC S2N_HVCK_NOT_MEM_NB THEN ASM_REWRITE_TAC[]]);;

(* The pure facts of a rejected share at 0x414c4: the allocator in a state  *)
(* hr with more live blocks than hh, and the public key blob nb of the new   *)
(* parameters either empty or the block at p that was allocated             *)
let S2N_HVCK_HEAP_REJECT = prove
 (`!(live:H->(int64#num)list) hh hr bl b1 b2 b3 nb p.
     s2n_ks_recv_heap_gcc13_O2 live hh bl b1 b2 b3 /\
     ALL (\(q,n). ~(q = word 0)) (live hh) /\
     (!x. MEM x (live hh) ==> MEM x (live hr)) /\
     (s2n_blobv_data nb = word 0
      ==> s2n_blobv_size nb = word 0 /\ s2n_blobv_alloc nb = word 0) /\
     (~(s2n_blobv_data nb = word 0)
      ==> s2n_blobv_data nb = p /\ ALL (\(q,m). ~(q = p)) (live hh) /\
          bit 0 (s2n_blobv_flags nb) /\ ~(s2n_blobv_alloc nb = word 0) /\
          MEM (p,val(s2n_blobv_alloc nb)) (live hr) /\
          val(s2n_blobv_size nb) <= val(s2n_blobv_alloc nb))
     ==> s2n_ks_recv_heap_gcc13_O2 live hr bl b1 b2 b3 /\
         (!x. MEM x bl ==> MEM x (live hr)) /\
         s2n_blob_freeable (live hr) nb /\
         ALL (\x. ~(FST x = s2n_blobv_data nb)) bl /\
         (s2n_blobv_data nb = word 0 \/
          ALL (\v. ~(s2n_blobv_data v = s2n_blobv_data nb)) [b1; b2; b3])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `s2n_ks_recv_heap_gcc13_O2 live (hr:H) bl b1 b2 b3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_HEAP_MONO THEN EXISTS_TAC `hh:H` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_ks_recv_heap_gcc13_O2; ALL] o
    check (fun th -> concl th =
      `s2n_ks_recv_heap_gcc13_O2 (live:H->(int64#num)list) hh bl b1 b2 b3`))
  THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `!x:int64#num. MEM x bl ==> MEM x (live(hr:H))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `!x:int64#num. MEM x (live(hh:H)) ==> MEM x (live(hr:H))` THEN
    UNDISCH_TAC `!x:int64#num. MEM x bl ==> MEM x (live(hh:H))` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bl:(int64#num)list`; `live(hh:H):(int64#num)list`]
    S2N_HVCK_LIVE_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `s2n_blobv_data nb = word 0` THENL
   [ASM_REWRITE_TAC[s2n_blob_freeable] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `s2n_blobv_data nb = word 0`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(s2n_blobv_data nb = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[s2n_blob_freeable; ALL] THEN
  SUBGOAL_THEN `~(p:int64 = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`bl:(int64#num)list`; `live(hh:H):(int64#num)list`;
                 `p:int64`] S2N_HVCK_LIVE_FRESH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun b -> MP_TAC(ISPECL [`live(hh:H):(int64#num)list`; b;
                                     `p:int64`] S2N_HVCK_FREEABLE_FRESH))
    [`b1:num`; `b2:num`; `b3:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[]);;

let S2N_HVCK_FREEABLE_FILTER_NEW = prove
 (`!l l' b nb.
     s2n_blob_freeable l b /\
     (!x:int64#num. MEM x l' <=>
                    MEM x l /\ ~MEM (FST x) (MAP s2n_blobv_data [nb; 0; 0])) /\
     (s2n_blobv_data nb = word 0 \/ ~(s2n_blobv_data b = s2n_blobv_data nb))
     ==> s2n_blob_freeable l' b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_freeable] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[MAP; MEM; FST; S2N_HVCK_BLOBV_DATA_0] THEN
  ASM_MESON_TAC[]);;

(* The free of the new parameters (blobs nb, 0, 0) at 0x414c4               *)
let S2N_HVCK_HEAP_FREE_NEW = prove
 (`!(live:H->(int64#num)list) h h' bl b1 b2 b3 nb.
     s2n_ks_recv_heap_gcc13_O2 live h bl b1 b2 b3 /\
     ALL (\x. ~(FST x = s2n_blobv_data nb)) bl /\
     ALL (\x. ~(FST x = word 0)) bl /\
     (s2n_blobv_data nb = word 0 \/
      ALL (\v. ~(s2n_blobv_data v = s2n_blobv_data nb)) [b1; b2; b3]) /\
     live h' = FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [nb; 0; 0]))
                      (live h)
     ==> s2n_ks_recv_heap_gcc13_O2 live h' bl b1 b2 b3 /\
         (!x. MEM x bl ==> MEM x (live h'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_ks_recv_heap_gcc13_O2; ALL] o
    check (fun th -> concl th =
      `s2n_ks_recv_heap_gcc13_O2 (live:H->(int64#num)list) h bl b1 b2 b3`))
  THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `!x:int64#num. MEM x (live(h':H)) <=>
                  MEM x (live(h:H)) /\
                  ~MEM (FST x) (MAP s2n_blobv_data [nb; 0; 0])`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[S2N_HVCK_MEM_FILTER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `(live:H->(int64#num)list) h'`)) THEN
  SUBGOAL_THEN `!x:int64#num. MEM x bl ==> MEM x (live(h':H))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      is_iff(snd(dest_forall(concl th))) then
      REWRITE_TAC[th] THEN ASSUME_TAC th else failwith "") THEN
    REWRITE_TAC[MAP; MEM; S2N_HVCK_BLOBV_DATA_0] THEN
    MP_TAC(ISPECL [`\x:int64#num. ~(FST x = s2n_blobv_data nb)`;
                   `bl:(int64#num)list`; `x:int64#num`]
      S2N_HVCK_ALL_MEM_MP) THEN
    MP_TAC(ISPECL [`\x:int64#num. ~(FST x = word 0)`;
                   `bl:(int64#num)list`; `x:int64#num`]
      S2N_HVCK_ALL_MEM_MP) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `MEM (x:int64#num) bl` THEN
      SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_ks_recv_heap_gcc13_O2; ALL] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_HVCK_FREEABLE_FILTER_NEW THEN
  MAP_EVERY EXISTS_TAC [`live(h:H):(int64#num)list`; `nb:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
    lhand(concl th) = `s2n_blobv_data nb = word 0`)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ALL] o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),l) -> is_list l && length(dest_list l) = 3
    | _ -> false)) THEN
  SIMP_TAC[]);;

(* The fields of the blob of 24 bytes v at a, from their reads             *)
let S2N_HVCK_BLOB_FIELDS = prove
 (`!(a:int64) v s.
     read (memory :> bytes(a,24)) s = v
     ==> read (memory :> bytes64 a) s = s2n_blobv_data v /\
         read (memory :> bytes32(word_add a (word 8))) s = s2n_blobv_size v /\
         read (memory :> bytes32(word_add a (word 12))) s =
         s2n_blobv_alloc v /\
         read (memory :> bytes8(word_add a (word 16))) s = s2n_blobv_flags v`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_blobv_data; s2n_blobv_size; s2n_blobv_alloc;
              s2n_blobv_flags] THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8) /\
                          2 EXP 96 = 2 EXP (8 * 12) /\
                          2 EXP 128 = 2 EXP (8 * 16) /\
                          2 EXP 32 = 2 EXP (8 * 4) /\
                          2 EXP 8 = 2 EXP (8 * 1)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* At 0x414c4, before the free of the new parameters at sp + 3496: the      *)
(* verdict bk of the entry, the state hr of the allocator, AWS-LC's region  *)
(* mr (mr1 before the key nkey of the new parameters was made), the client's *)
(* blobs and KEM group key, and the public key blob nb1 and key nkey of the  *)
(* new parameters (their other blobs empty)                                  *)
let s2n_hvck_R_ex =
  "(?(bk:bool) (hr:H) (mr1:num) (mr:num) (cr1:num) (cr2:num) (cr3:num) " ^
  "(kr:int64) (nb1:num) (nkey:int64). " ^
  String.concat " /\\ "
   ([s2n_hvck_kept_cc s2n_hvck_ccf1] @
    s2n_hvck_kept_k
     (s2n_hvck_kst_v "(i + 1)" "(APPEND (vk:bool list) [bk])") @
    ["read (memory :> bytes (ka,kl)) s = mr";
     "read (memory :> bytes64 (word_add conn (word 656))) s = (ce2:int64)";
     "read (memory :> bytes (word_add conn (word 784),24)) s = cr1";
     "read (memory :> bytes (word_add conn (word 808),24)) s = cr2";
     "read (memory :> bytes (word_add conn (word 832),24)) s = cr3";
     "read (memory :> bytes64 (word_add conn (word 864))) s = kr";
     "read (memory :> bytes (word_add stackpointer (word 3512),24)) s = nb1";
     "read (memory :> bytes (word_add stackpointer (word 3536),24)) s = 0";
     "read (memory :> bytes (word_add stackpointer (word 3560),24)) s = 0";
     "read (memory :> bytes64 (word_add stackpointer (word 3592))) s = nkey";
     s2n_hvck_hkeep_tm "hr";
     "s2n_ks_recv_heap_gcc13_O2 (live:H->(int64#num)list) hr " ^
     "(bl:(int64#num)list) cr1 cr2 cr3";
     "s2n_blob_freeable (live hr) nb1";
     "ALL (\\x. ~(FST x = s2n_blobv_data nb1)) bl";
     "(s2n_blobv_data nb1 = word 0 \\/ " ^
     "ALL (\\v. ~(s2n_blobv_data v = s2n_blobv_data nb1)) [cr1; cr2; cr3])";
     "s2n_ks_recv_kex_gcc13_O2 (kv:num->int64->kex_obj option) (ko:num->K) " ^
     "(m:num) (ce0:int64) (kce0:int64) mr1 ce2 kr";
     s2n_hvck_pure_key "(i + 1)" s2n_hvck_ccf1 "mr1" "ce2";
     "evp_kex_frame kv ko mr1 nkey mr";
     "(~(nkey = word 0) ==> kv mr1 nkey = NONE /\\ " ^
     "(?w. kv mr nkey = SOME(Kex_pkey w)))";
     "(nkey = word 0 ==> mr = mr1)"]) ^ ")";;

let s2n_hvck_R =
  s2n_hvck_q
   (s2n_hvck_common @ s2n_hvck_loop_regs @ s2n_hvck_iter @
    ["read X27 s = word_add stackpointer (word 3496)";
     s2n_hvck_R_ex; s2n_hvck_tables_tm]);;

(* A call through the heap (S2N_KGF_SUB_TAC of s2n_kem_group_free_proof.ml  *)
(* with the callee's addresses normalised and its theorem rewritten with    *)
(* thrw, the theorems prerw for its precondition, and post sv sv' run on    *)
(* the facts after it, before the frame is restarted)                       *)
let S2N_HVCK_HSUB_TAC (execth,subth) thrw prerw post =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = REWRITE_RULE thrw
                (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                   (SPECL ilist subth)) in
    S2N_HVCK_HIDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_HVCK_HSTACK_NORM_CONV) th1))
    THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_HVCK_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC prerw THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "HSUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    post sv sv' THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_HVCK_HSNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* The allocator's regions apart from the image, the data, the TLS block,  *)
(* the stack and AWS-LC's region, as separate facts                         *)
let S2N_HVCK_REGIONS_SPLIT_TAC =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),Var("regions",_)) ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ALLPAIRS; ALL] th)
    | _ -> failwith "S2N_HVCK_REGIONS_SPLIT_TAC");;

(* The snapshot of the allocator at sv from hkeep: heap_repr, the contents   *)
(* of the caller's blocks bl, and that they lie in the owned regions         *)
let S2N_HVCK_HKEEP_SNAP_TAC sv =
  W(fun (asl,w) ->
    let hk = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("s2n_hvck_hkeep",_),l -> length l = 6 && last l = sv
      | _ -> false) asl) in
    let h = el 2 (snd(strip_comb(concl hk))) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hkth = REWRITE_RULE[s2n_hvck_hkeep] hk in
    let lth = MATCH_MP S2N_HVCK_BL_LIVE
                (CONJ model_th (CONJ (CONJUNCT1 hkth)
                                     (CONJUNCT2(CONJUNCT2 hkth)))) in
    let _ = h in
    STRIP_ASSUME_TAC hkth THEN STRIP_ASSUME_TAC lth THEN
    S2N_HVCK_REGIONS_SPLIT_TAC THEN
    S2N_HVCK_HSNAPSHOT_TAC sv);;

(* The fields of a blob of 24 bytes at a, as reads at s                     *)
let S2N_HVCK_BLOB_READS = prove
 (`!(a:int64) s.
     s2n_blobv_data (read (memory :> bytes(a,24)) s) =
     read (memory :> bytes64 a) s /\
     s2n_blobv_size (read (memory :> bytes(a,24)) s) =
     read (memory :> bytes32(word_add a (word 8))) s /\
     s2n_blobv_alloc (read (memory :> bytes(a,24)) s) =
     read (memory :> bytes32(word_add a (word 12))) s /\
     s2n_blobv_flags (read (memory :> bytes(a,24)) s) =
     read (memory :> bytes8(word_add a (word 16))) s`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `read (memory :> bytes(a,24)) s`; `s:armstate`]
    S2N_HVCK_BLOB_FIELDS) THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_HVCK_BLOBV_0 = prove
 (`s2n_blobv_data 0 = word 0 /\ s2n_blobv_size 0 = word 0 /\
   s2n_blobv_alloc 0 = word 0 /\ s2n_blobv_flags 0 = word 0`,
  REWRITE_TAC[s2n_blobv_data; s2n_blobv_size; s2n_blobv_alloc;
              s2n_blobv_flags] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HVCK_ZX16_NZ = prove
 (`!x:int16. ~(x = word 0) ==> ~(word_zx x:int32 = word 0) /\
                               val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN SUBGOAL_THEN `val(x:int16) MOD 2 EXP 32 = val x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(x:int16) < 2 EXP 16` THEN
    ARITH_TAC;
    SIMP_TAC[]]);;

(* The contracts of s2n_kem_recv_public_key and s2n_kem_group_free          *)
let s2n_hvck_krecv_th =
  REWRITE_RULE[s2n_ks_kem_recv_contract_gcc13_O2]
   (ASSUME `s2n_ks_kem_recv_contract_gcc13_O2 pc 3296 regions
             (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
             (alloc:H->num->int64#H) fm ff tga msf mmf tlsb ea el ev`);;

let s2n_hvck_kfree_th =
  REWRITE_RULE[s2n_ks_kem_free_contract_gcc13_O2]
   (ASSUME `s2n_ks_kem_free_contract_gcc13_O2 pc 3184 regions
             (heap_repr:H->armstate->bool) (live:H->(int64#num)list) ff tga
             msf pff tlsb ea el ev ka kl (kv:num->int64->kex_obj option)
             (ko:num->K)`);;

(* After s2n_kem_recv_public_key: the contents of the caller's blocks kept, *)
(* from those of all live blocks                                            *)
let s2n_hvck_krecv_post sv sv' =
  W(fun (asl,w) ->
    let allth = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),_),s1)),
          Comb(Comb(Const("read",_),_),s2)))),
             _) -> s1 = sv' && s2 = sv
      | _ -> false) asl) in
    let blth = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),_),s1)),Comb(Var("cont",_),_)))),
             Var("bl",_)) -> s1 = sv
      | _ -> false) asl) in
    let memth = snd(find (fun (_,th) ->
      match concl th with
        Comb(Const("!",_),Abs(Var("x",_),Comb(Comb(Const("==>",_),
          Comb(Comb(Const("MEM",_),_),Var("bl",_))),
          Comb(Comb(Const("MEM",_),_),Comb(_,h))))) ->
          rand(rand(concl allth)) = h
      | _ -> false) asl) in
    ASSUME_TAC(MATCH_MP S2N_HVCK_BL_KEEP
      (CONJ memth (CONJ allth blth))) THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_cond(concl th) &&
         (free_in `h1:H` (concl th) || free_in `hh:H` (concl th)) then
        MP_TAC th THEN ASM_REWRITE_TAC[] THEN
        W(fun (_,w') -> if is_imp w' && lhand w' = concl th
                        then FAIL_TAC "unresolved" else STRIP_TAC)
      else NO_TAC)));;

(* The read cursor and the length of the share for s2n_kem_recv_public_key *)
let s2n_hvck_lenw =
  `word(LENGTH(SND(EL i (es:(int16#byte list)list)))):int32`;;

(* The conditions of s2n_kem_recv_public_key on the cursors (with the read *)
(* cursor rct, 0 or the size of the ECC share), in the forms of the        *)
(* contract rewritten with s2n_hvck_krecv_rw                               *)
let S2N_HVCK_KRECV_FACTS_TAC rct =
  let lenk = s2n_hvck_lenk in
  let ef = not(rct = `word 0:int32`) in
  let tms =
    if ef then
      [mk_binop `(<=):num->num->bool` s2n_hvck_cs lenk;
       mk_neg(mk_binop `(<):num->num->bool` lenk
         (mk_binop `(+):num->num->num` s2n_hvck_cs s2n_hvck_pk))]
    else
      [mk_neg(mk_binop `(<):num->num->bool` lenk s2n_hvck_pk)] in
  MAP_EVERY (fun t ->
    SUBGOAL_THEN t ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        mk_eq(mk_binop `(+):num->num->num` s2n_hvck_cs s2n_hvck_pk,
              lenk))) THEN ARITH_TAC;
      ALL_TAC]) tms;;

(* The rewrites of the contract of s2n_kem_recv_public_key: the values of  *)
(* the 32-bit length and read cursor                                       *)
let s2n_hvck_krecv_rw asl rct =
  let lth = TAC_PROOF((asl,
     mk_eq(mk_comb(`val:int32->num`,s2n_hvck_lenw),s2n_hvck_lenk)),
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      `LENGTH(SND(EL i (es:(int16#byte list)list))) < 65536`)) THEN
    ARITH_TAC) in
  let cth = TAC_PROOF(([],
     `val(word(val((kcs:num->byte) m2)):int32) = val(kcs m2)`),
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `(kcs:num->byte) m2` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC) in
  let _ = rct in
  [lth; cth; VAL_WORD_0; ADD_CLAUSES; LE_0; LE_REFL];;

(* The facts of the allocation for the case of p                          *)
let S2N_HVCK_PCASE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) &&
       (lhand(concl th) = `p:int64 = word 0` ||
        lhand(concl th) = `~(p:int64 = word 0)`)
    then MP_TAC th THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    else NO_TAC));;

let s2n_hvck_krecv_call rct k =
  let addr = mk_binop `word_add:int64->int64->int64`
               `word_add bdata (word(val(cur:int32) + 4)):int64`
               (mk_comb(`word:num->int64`,mk_comb(`val:int32->num`,rct))) in
  let xt = vsubst [addr,`a:int64`]
             `read (memory :> bytes(a,val((kpk:num->int16) m2))) s` in
  ASM_CASES_TAC `(kpk:num->int16) m2 = word 0` THENL
   [ALL_TAC;
    MP_TAC(SPEC `(kpk:num->int16) m2` S2N_HVCK_ZX16_NZ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `p:int64 = word 0` THEN S2N_HVCK_PCASE_TAC] THEN
  W(fun (asl,w) ->
    S2N_HVCK_HSUB_TAC (s2n_hvck_ex,s2n_hvck_krecv_th)
     (s2n_hvck_krecv_rw asl rct) [S2N_HVCK_ALL_T]
     s2n_hvck_krecv_post
     [`word_add stackpointer (word 3456):int64`;
      `word_add stackpointer (word 3504):int64`; `kkmm:int64`;
      `(kpk:num->int16) m2`;
      `word_add bdata (word(val(cur:int32) + 4)):int64`; s2n_hvck_lenw;
      rct; s2n_hvck_lenw; xt; `hh:H`;
      `\blk:int64#num. read (memory :> bytes blk) s`; `p:int64`; `h1:H`;
      `read X30 s`; `read SP s`] k) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES]) THEN
  TRY(FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("bit",_),n),(Comb(Comb(Const("read",_),_),_) as r))
        when n = `0` -> ABBREV_TAC (mk_eq(`fl:byte`,r))
    | _ -> failwith ""));;

(* s2n_client_key_share_recv_hybrid_partial_ecc, with its result split      *)
let s2n_hvck_hyb_call rct off k =
  s2n_hvck_sim2
 S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add stackpointer (word 3456):int64`;
    `word_add stackpointer (word 3496):int64`; `kgm:int64`;
    `kcvm:int64`; `word_add bdata (word(val(cur:int32) + 4)):int64`;
    rct; s2n_hvck_lenw; `(kcs:num->byte) m2`; `(kcnid:num->int32) m2`;
    list_mk_comb(`SUB_LIST:num#num->byte list->byte list`,
      [mk_pair(off,s2n_hvck_cs); s2n_hvck_ki]);
    `mm2:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `pnf:int64`; `stf:int64`; `s1f:int64`; `cnf:int64`; `pif:int64`;
    `scf:int64`; `pgf:int64`; `cff:int64`; `pff:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pt:num->byte list->byte list`] k THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES]) THEN
  ASM_CASES_TAC `pk:int64 = word 0` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_cond(concl th) && free_in `pk:int64` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(fun th ->
    if concl th = `pk:int64 = word 0` then SUBST_ALL_TAC th else NO_TAC))
  THEN
  TRY(FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),_),Var("pk",_))),
           Comb(Const("SOME",_),Comb(Const("Kex_pkey",_),x))) ->
        let wv = mk_var("w",type_of x) in
        ASSUME_TAC(EXISTS(mk_exists(wv,subst [wv,x] (concl th)),x) th)
    | _ -> NO_TAC));;

let s2n_hvck_spk k =
  mk_binop `word_add:int64->int64->int64` `stackpointer:int64`
    (mk_comb(`word:num->int64`,mk_small_numeral k));;

let s2n_hvck_connk k =
  mk_binop `word_add:int64->int64->int64` `conn:int64`
    (mk_comb(`word:num->int64`,mk_small_numeral k));;

(* The 24 bytes at a at the current state from its three bytes64 words     *)
let S2N_HVCK_V24_TAC a =
  W(fun (asl,w) ->
    let s = rand w in
    let th = CONV_RULE(RAND_CONV s2n_hvck_addr_conv)
               (ISPECL [a; s] S2N_READ_BYTES24) in
    MP_TAC th THEN ASM_REWRITE_TAC[VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES] THEN
    DISCH_TAC);;

(* After the initialisation of the new parameters (at 0x41440): the words   *)
(* of the zeroed part and its three blobs                                  *)
let S2N_HVCK_ZINIT_TAC =
  MAP_EVERY (fun k -> S2N_HVCK_B64_TAC (s2n_hvck_spk k))
    [3512; 3528; 3544; 3560; 3576] THEN
  MAP_EVERY (fun k -> S2N_HVCK_V24_TAC (s2n_hvck_spk k))
    [3512; 3536; 3560];;

(* Before the copy at 0x41490: the public key blob nbv of the new           *)
(* parameters (its fields from s2n_kem_recv_public_key), its unknown words  *)
(* abbreviated, and the bytes128 words to be copied                        *)
let S2N_HVCK_COPY_PRE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let st t = vsubst [s,`s:armstate`] t in
    let a = s2n_hvck_spk 3512 in
    let bth = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                (ISPECL [a; s] S2N_HVCK_BLOB_READS) in
    MP_TAC bth THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    SUBGOAL_THEN
     (mk_comb(`(bit 0):byte->bool`,
        mk_comb(`s2n_blobv_flags`,
          st `read (memory :> bytes(word_add stackpointer (word 3512),24))
                    s`)))
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC (mk_eq(`nbv:num`,
      st `read (memory :> bytes(word_add stackpointer (word 3512),24)) s`))
    THEN
    ABBREV_TAC (mk_eq(`qb:int64`,
      st `read (memory :> bytes64(word_add stackpointer (word 3520))) s`))
    THEN
    ABBREV_TAC (mk_eq(`qc:int64`,
      st `read (memory :> bytes64(word_add stackpointer (word 3528))) s`))
    THEN
    MP_TAC(CONV_RULE(RAND_CONV s2n_hvck_addr_conv)
             (ISPECL [a; s] S2N_READ_BYTES24)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MAP_EVERY (fun k -> TRY(S2N_HVCK_B128_TAC (s2n_hvck_spk k)))
      [3496; 3512; 3528; 3544; 3560; 3576]);;

(* After the copy, at 0x414c4: the client's parameters and the zeroed new  *)
(* ones                                                                   *)
let S2N_HVCK_COPY_POST_TAC =
  MAP_EVERY (fun k -> S2N_HVCK_B64_TAC (s2n_hvck_connk k))
    [768; 784; 800; 816; 832; 848] THEN
  MAP_EVERY (fun k -> S2N_HVCK_B64_TAC (s2n_hvck_spk k))
    [3496; 3512; 3528; 3544; 3560; 3576] THEN
  MAP_EVERY (fun k -> S2N_HVCK_V24_TAC (s2n_hvck_connk k))
    [784; 808; 832] THEN
  MAP_EVERY (fun k -> S2N_HVCK_V24_TAC (s2n_hvck_spk k))
    [3512; 3536; 3560];;

let s2n_hvck_value asl t =
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = t)
                     asl)));;

let s2n_hvck_heap_state asl s =
  let th = snd(find (fun (_,th) ->
    match concl th with
      Comb(Comb(Var("heap_repr",_),_),s') -> s' = s
    | _ -> false) asl) in
  rand(rator(concl th));;

(* The proof of the goal at the final state: the conjuncts that are among  *)
(* the assumptions, then the existential with the witnesses ws             *)
let S2N_HVCK_EXFIN_TAC ws extra =
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  W(fun (asl,w) ->
    if is_exists w then
      MAP_EVERY EXISTS_TAC ws THEN REWRITE_TAC[s2n_hvck_hkeep] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(ASM_REWRITE_TAC extra THEN NO_TAC) THEN
      TRY(REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ASM_REWRITE_TAC[] THEN
          ARITH_TAC)
    else ASM_REWRITE_TAC extra);;

(* The end of the free of the new parameters: the invariant for i + 1      *)
let S2N_HVCK_RFREE_END_TAC =
  W(fun (asl,w) ->
    let s = `s4:armstate` in
    let st t = vsubst [s,`s:armstate`] t in
    let value t = s2n_hvck_value asl t in
    let h' = s2n_hvck_heap_state asl s in
    let m'' = value (st `read (memory :> bytes (ka,kl)) s`) in
    let cr k = value (st (subst [s2n_hvck_connk k,`a:int64`]
                 `read (memory :> bytes (a,24)) s`)) in
    let kr = value (st `read (memory :> bytes64 (word_add conn (word 864))) s`)
    and ce = value (st `read (memory :> bytes64 (word_add conn (word 656))) s`)
    in
    let nk0 = `~(nkey:int64 = word 0)` in
    MP_TAC(ISPECL [`live:H->(int64#num)list`; `hr:H`; h';
                   `bl:(int64#num)list`; `cr1:num`; `cr2:num`; `cr3:num`;
                   `nb1:num`] S2N_HVCK_HEAP_FREE_NEW) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`kv:num->int64->kex_obj option`; `ko:num->K`; `mr1:num`;
                   `mr:num`; m''; `nkey:int64`] S2N_HVCK_FRAME_FREED) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY (fun f -> FIRST_ASSUM(MP_TAC o check (fun th ->
          is_imp(concl th) && lhand(concl th) = nk0 && f(rand(concl th)))))
        [is_exists; (fun t -> not(is_exists t))] THEN
      MESON_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`kv:num->int64->kex_obj option`; `ko:num->K`; `m:num`;
                   `ce0:int64`; `kce0:int64`; `mr1:num`; m''; `ce2:int64`;
                   `kr:int64`] S2N_HVCK_KEX_FRAME0) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL (s2n_hvck_key_args @
                   [s2n_hvck_ents1; s2n_hvck_cc1; `mr1:num`; m'';
                    `ce2:int64`; `word 0:int64`]) S2N_HVCK_FRAME) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
       MESON_TAC[]);
      DISCH_TAC] THEN
    S2N_HVCK_EXFIN_TAC
     [`APPEND (vc:bool list) [bc]`; `APPEND (vk:bool list) [bk]`; h'; m'';
      cr 784; cr 808; cr 832; ce; kr] [S2N_HVCK_VER_STEP; S2N_HVCK_BK_NEW]);;



let S2N_HVCK_KEY_OR = prove
 (`!(kv:num->int64->kex_obj option) m1 m k.
     (~(k = word 0) ==> ?w. kv m1 k = NONE /\ kv m k = SOME(Kex_pkey w))
     ==> (k = word 0 \/ ?v. kv m k = SOME(Kex_pkey v))`,
  MESON_TAC[]);;

(* The free of the new parameters at 0x414c4, which ends the iteration     *)
let S2N_HVCK_RFREE_TAC =
  S2N_HVCK_KEEPT_TAC THEN S2N_HVCK_EXPRE_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_HVCK_HKEEP_SNAP_TAC `s0:armstate` THEN
  ASSUME_TAC(SPEC `(live:H->(int64#num)list) hr` S2N_HVCK_FREEABLE_0) THEN
  ASSUME_TAC(SPEC `nb1:num` S2N_HVCK_DISTINCT_00) THEN
  FIRST_ASSUM(fun th1 -> FIRST_ASSUM(fun th2 ->
    ASSUME_TAC(MATCH_MP S2N_HVCK_NOT_MEM_NB (CONJ th1 th2)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HVCK_KEY_OR o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(nkey:int64 = word 0)`)) THEN
  ARM_STEPS_TAC s2n_hvck_ex [1;2] THEN
  S2N_HVCK_HSUB_TAC (s2n_hvck_ex,s2n_hvck_kfree_th) [] []
   (fun _ _ -> ALL_TAC)
   [`word_add stackpointer (word 3496):int64`; `nb1:num`; `0`; `0`;
    `nkey:int64`; `bl:(int64#num)list`; `mr:num`; `hr:H`;
    `cont:int64#num->num`; `read X30 s`; `read SP s`] 3 THEN
  ARM_STEPS_TAC s2n_hvck_ex [4] THEN
  S2N_HVCK_HFINAL_TAC `s4:armstate` THEN
  S2N_HVCK_RFREE_END_TAC;;

(* The share's bytes against the allocator's regions and the end of memory *)
let S2N_HVCK_KH_FACTS_TAC =
  let lenk = s2n_hvck_lenk in
  let base = `word_add bdata (word(val(cur:int32) + 4)):int64` in
  let arith_tac =
    MAP_EVERY UNDISCH_TAC
     [`val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
       LENGTH(SND(EL i es)) <= val(wc:int32)`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list))) = val(cur:int32)`;
      `val(wc:int32) <= val(bsize:int32)`;
      `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`] THEN
    ARITH_TAC in
  SUBGOAL_THEN
   (mk_binop `(<=):num->num->bool`
     (mk_binop `(+):num->num->num` (mk_comb(`val:int64->num`,base)) lenk)
     `2 EXP 64`) ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    MP_TAC(ISPEC `cur:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(val(cur:int32) + 4) MOD 2 EXP 64 = val cur + 4 /\
                  (val(bdata:int64) + val cur + 4) MOD 2 EXP 64 =
                  val bdata + val cur + 4`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THENL
       [UNDISCH_TAC `val(cur:int32) < 2 EXP 32` THEN ARITH_TAC; arith_tac];
      arith_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
      mk_comb(`nonoverlapping:int64#num->int64#num->bool`,mk_pair(base,lenk))),
      `regions:(int64#num)list`)) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_ALL_SUB THEN EXISTS_TAC `val(bsize:int32)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; arith_tac];
    ALL_TAC];;

(* The share's ECC part not at NULL (after the KEM part when it comes first) *)
let S2N_HVCK_KH_NZ_TAC off =
  let x = mk_binop `(+):num->num->num` `val(cur:int32) + 4` off in
  let t1 = mk_neg(mk_eq(mk_binop `word_add:int64->int64->int64` `bdata:int64`
                          (mk_comb(`word:num->int64`,x)),`word 0:int64`)) in
  SUBGOAL_THEN t1 ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_ADD_NONZERO THEN
    EXISTS_TAC `val(bsize:int32) + 1` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `(kcs:num->byte) m2` VAL_BOUND) THEN
    MP_TAC(ISPEC `(kpk:num->int16) m2` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8; DIMINDEX_16] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(bdata:int64) + val(bsize:int32) < 2 EXP 64`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list))) + 4 +
       LENGTH(SND(EL i es)) <= val(wc:int32)`;
      `val(rc:int32) + 2 + LENGTH(tls_list tls_key_share_entry
         (SUB_LIST(0,i) (es:(int16#byte list)list))) = val(cur:int32)`;
      `val(wc:int32) <= val(bsize:int32)`;
      mk_eq(mk_binop `(+):num->num->num` s2n_hvck_cs s2n_hvck_pk,
            s2n_hvck_lenk)] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_neg(mk_eq(mk_binop `word_add:int64->int64->int64`
      `word_add bdata (word(val(cur:int32) + 4)):int64`
      (mk_comb(`word:num->int64`,off)),`word 0:int64`))) ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* A region of the connection apart from the NULL byte                      *)
let S2N_HVCK_APART_NULL = prove
 (`!(p:int64) k n m. ~(p = word 0) /\ val p + m <= 2 EXP 64 /\ k + n <= m
     ==> nonoverlapping (word_add p (word k),n) (word 0,1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  REWRITE_TAC[ARITH_RULE `j < 1 <=> j = 0`] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:int64`; `k + i:num`; `m:num`] S2N_HVCK_ADD_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* The free of the client's parameters (AWS-LC's region m1 and the new key   *)
(* at the call), before the copy of the new ones                            *)
let s2n_hvck_cfree_call k =
  W(fun (asl,w) ->
    let s = rand w in
    let st t = vsubst [s,`s:armstate`] t in
    let m1 = s2n_hvck_value asl (st `read (memory :> bytes (ka,kl)) s`)
    and nk = s2n_hvck_value asl
      (st `read (memory :> bytes64 (word_add stackpointer (word 3592))) s`) in
    SUBGOAL_THEN
     `s2n_ks_recv_heap_gcc13_O2 (live:H->(int64#num)list) h1
        (bl:(int64#num)list) cb1 cb2 cb3`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HVCK_HEAP_MONO THEN EXISTS_TAC `hh:H` THEN
      ASM_REWRITE_TAC[MEM] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_ks_recv_heap_gcc13_O2;
      ALL] o check (fun th -> concl th =
       `s2n_ks_recv_heap_gcc13_O2 (live:H->(int64#num)list) h1
          (bl:(int64#num)list) cb1 cb2 cb3`)) THEN
    SUBGOAL_THEN (subst [m1,`m1:num`]
     `kce = word 0 \/
      ?v. (kv:num->int64->kex_obj option) m1 kce = SOME(Kex_pkey v)`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HVCK_KEY_KEPT THEN
      MAP_EVERY EXISTS_TAC [`ko:num->K`; `mm2:num`; nk] THEN
      REWRITE_TAC[EVP_KEX_FRAME_REFL] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_ks_recv_kex_gcc13_O2] o
        check (fun th -> match strip_comb(concl th) with
          Const("s2n_ks_recv_kex_gcc13_O2",_),l -> length l = 8 &&
            el 5 l = `mm2:num`
        | _ -> false)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `768`; `104`; `4280`]
      S2N_HVCK_APART_NULL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
    S2N_HVCK_HSUB_TAC (s2n_hvck_ex,s2n_hvck_kfree_th) [] []
     (fun _ _ -> ALL_TAC)
     [`word_add conn (word 768):int64`; `cb1:num`; `cb2:num`; `cb3:num`;
      `kce:int64`; `bl:(int64#num)list`; m1; `h1:H`;
      `cont:int64#num->num`; `read X30 s`; `read SP s`] k);;

(* The proof of s2n_hvck_R at the final state s of a path from 0x41400     *)
let S2N_HVCK_NONE_NORM_TAC =
  W(fun (asl,w) ->
    try let th = snd(find (fun (_,th) ->
          concl th = `word (pc + 1017488):int64 = kcvm`) asl) in
        RULE_ASSUM_TAC(fun t -> if concl t = concl th then t
                                else REWRITE_RULE[th] t)
    with Failure _ -> ALL_TAC);;

let S2N_HVCK_R_PROVE_TAC s =
  S2N_HVCK_NONE_NORM_TAC THEN
  W(fun (asl,w) ->
    let st t = vsubst [s,`s:armstate`] t in
    let value t = s2n_hvck_value asl t in
    let cs = map (concl o snd) asl in
    let accept =
      mem (st `read (memory :> bytes64 (word_add conn (word 768))) s =
               kgm:int64`) cs in
    let hr = s2n_hvck_heap_state asl s in
    let mr = value (st `read (memory :> bytes (ka,kl)) s`) in
    let nkey = value
      (st `read (memory :> bytes64 (word_add stackpointer (word 3592))) s`) in
    let nk0 = nkey = `word 0:int64` in
    let mr1 = if nk0 then mr else `mm2:num` in
    let cr k = value (st (subst [s2n_hvck_connk k,`a:int64`]
                 `read (memory :> bytes (a,24)) s`)) in
    let kr = value
      (st `read (memory :> bytes64 (word_add conn (word 864))) s`) in
    let nbt =
      st `read (memory :> bytes(word_add stackpointer (word 3512),24)) s` in
    let nb1,nbfields = try value nbt,false with Failure _ -> nbt,true in
    let ws = [if accept then `T` else `F`; hr; mr1; mr; cr 784; cr 808;
              cr 832; kr; nb1; nkey] in
    let fields_tac =
      if not nbfields then ALL_TAC else
      let a = s2n_hvck_spk 3512 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
               (ISPECL [a; s] S2N_HVCK_BLOB_READS)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
      TRY(SUBGOAL_THEN
           (mk_comb(`(bit 0):byte->bool`,mk_comb(`s2n_blobv_flags`,nbt)))
           ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) in
    let facts_tac =
      DISCH_THEN(fun th -> MAP_EVERY (fun c ->
        ASSUME_TAC c THEN ASSUME_TAC(REWRITE_RULE[ALL] c)) (CONJUNCTS th)) in
    let ants_tac =
      REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       (REWRITE_TAC[] THEN NO_TAC) ORELSE
       (ASM_REWRITE_TAC[MEM; LE_REFL; S2N_HVCK_BLOBV_0] THEN NO_TAC) ORELSE
       (ASM_REWRITE_TAC[MEM] THEN MESON_TAC[])) in
    let heap_tac =
      if accept then
        MP_TAC(ISPECL [`live:H->(int64#num)list`; `hh:H`; `h1:H`; hr;
                       `bl:(int64#num)list`; `cb1:num`; `cb2:num`; `cb3:num`;
                       cr 784; `p:int64`; `val((kpk:num->int16) m2)`]
                 S2N_HVCK_HEAP_ACCEPT) THEN
        ANTS_TAC THENL [ants_tac; facts_tac]
      else
        MP_TAC(ISPECL [`live:H->(int64#num)list`; `hh:H`; hr;
                       `bl:(int64#num)list`; `cb1:num`; `cb2:num`; `cb3:num`;
                       nb1; `p:int64`] S2N_HVCK_HEAP_REJECT) THEN
        ANTS_TAC THENL [ants_tac; facts_tac] in
    let kex_tac =
      if accept then
        let m1 =
          try last(snd(strip_comb(find (fun c ->
            match strip_comb c with
              Const("evp_kex_frame",_),[_;_;m0;k;_] ->
                m0 = `mm2:num` && k = kr
            | _ -> false) cs)))
          with Failure _ -> `mm2:num` in
        MP_TAC(ISPECL [`kv:num->int64->kex_obj option`; `ko:num->K`; `m:num`;
                       `ce0:int64`; `kce0:int64`; `mm2:num`; `ce2:int64`;
                       `kce:int64`; kr; m1; mr] S2N_HVCK_KEX_NEWKCE) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE
           (REWRITE_TAC[EVP_KEX_FRAME_REFL] THEN NO_TAC) ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC));
          DISCH_TAC]
      else if nk0 && not(mr = `mm2:num`) then
        MP_TAC(ISPECL [`kv:num->int64->kex_obj option`; `ko:num->K`; `m:num`;
                       `ce0:int64`; `kce0:int64`; `mm2:num`; mr; `ce2:int64`;
                       `kce:int64`] S2N_HVCK_KEX_FRAME0) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]
      else ALL_TAC in
    let key_tac =
      if accept then
        let m1 =
          try last(snd(strip_comb(find (fun c ->
            match strip_comb c with
              Const("evp_kex_frame",_),[_;_;m0;k;_] ->
                m0 = `mm2:num` && k = kr
            | _ -> false) cs)))
          with Failure _ -> `mm2:num` in
        MP_TAC(ISPECL (s2n_hvck_key_args @
                       [s2n_hvck_ents1; s2n_hvck_cc1; `m:num`; `ce0:int64`;
                        `kce0:int64`; `mm2:num`; `ce2:int64`; `kce:int64`;
                        kr; m1; mr]) S2N_HVCK_NEWKCE) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE
           (REWRITE_TAC[EVP_KEX_FRAME_REFL] THEN NO_TAC) ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC));
          DISCH_TAC]
      else if nk0 && not(mr = `mm2:num`) then
        MP_TAC(ISPECL (s2n_hvck_key_args @
                       [s2n_hvck_ents1; s2n_hvck_cc1; `mm2:num`; mr;
                        `ce2:int64`; `word 0:int64`]) S2N_HVCK_FRAME) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           MESON_TAC[]);
          DISCH_TAC]
      else ALL_TAC in
    fields_tac THEN heap_tac THEN kex_tac THEN key_tac THEN
    S2N_HVCK_EXFIN_TAC ws
     [s2n_hvck_kst1_th asl; S2N_HVCK_BLOBV_0; EVP_KEX_FRAME_REFL;
      S2N_HVCK_FREEABLE_0; S2N_HVCK_VER_STEP]);;

let S2N_HVCK_R_END_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    S2N_HVCK_HFINAL_TAC s THEN S2N_HVCK_R_PROVE_TAC s);;

(* A path from 0x41400 for a hybrid group with the shares in the order of   *)
(* cfg (`none`: the KEM share only, `kf`: KEM first, `ef`: ECC first)       *)
let S2N_HVCK_KHPATH_TAC cfg =
  let w0 = `word 0:int32`
  and wpk = mk_comb(`word:num->int32`,s2n_hvck_pk)
  and wcs = mk_comb(`word:num->int32`,s2n_hvck_cs) in
  let krc,(hrc,hoff),parts =
    match cfg with
      "none" -> w0,(w0,`0`),[`0`,s2n_hvck_pk]
    | "kf" -> w0,(wpk,s2n_hvck_pk),
              [`0`,s2n_hvck_pk; s2n_hvck_pk,s2n_hvck_cs]
    | _ -> wcs,(w0,`0`),[`0`,s2n_hvck_cs; s2n_hvck_cs,s2n_hvck_pk] in
  let parts = (`0`,s2n_hvck_lenk)::parts in
  let subs =
    [layout "s2n_kem_recv_public_key", s2n_hvck_krecv_call krc;
     layout "s2n_client_key_share_recv_hybrid_partial_ecc",
       s2n_hvck_hyb_call hrc hoff;
     layout "s2n_kem_group_free", s2n_hvck_cfree_call] in
  let run stops = S2N_HVCK_RUNSUB_TAC subs stops s2n_hvck_kparse_thss in
  S2N_HVCK_KEEPT_TAC THEN
  S2N_HVCK_KPATH_INIT_TAC THEN
  ABBREV_TAC `kgm = (kg:num->int64) m2` THEN
  ABBREV_TAC `kcvm = (kcv:num->int64) m2` THEN
  ABBREV_TAC `kkmm = (kkm:num->int64) m2` THEN
  S2N_HVCK_HKEEP_SNAP_TAC `s0:armstate` THEN
  MP_TAC(ISPEC `(alloc:H->num->int64#H) hh (val((kpk:num->int16) m2))`
    PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `h1:H`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `hh:H`;
                 `s0:armstate`; `val((kpk:num->int16) m2)`; `p:int64`; `h1:H`]
    ALLOCATOR_MODEL_ALLOC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC s2n_hvck_ex [1] THEN run [0x414c4; 0x41440] THEN
  S2N_HVCK_ZINIT_TAC THEN
  S2N_HVCK_KFACTS_TAC parts THEN S2N_HVCK_KSEP_TAC parts THEN
  S2N_HVCK_KH_FACTS_TAC THEN
  (if cfg = "kf" then S2N_HVCK_KH_NZ_TAC s2n_hvck_pk else ALL_TAC) THEN
  SUBGOAL_THEN `3232 <= val(word_add stackpointer (word 3296):int64)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `3296 <= val(word_add stackpointer (word 3296):int64)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  S2N_HVCK_KRECV_FACTS_TAC krc THEN
  run [0x414c4; 0x41490] THEN
  W(fun g -> if s2n_hvck_pcoff g = 0x41490 then
     S2N_HVCK_COPY_PRE_TAC THEN run [0x414c4] THEN
     S2N_HVCK_COPY_POST_TAC
   else ALL_TAC) THEN
  S2N_HVCK_R_END_TAC;;

let S2N_HVCK_KPARSE_TAC =
  S2N_HVCK_KPARSE_PRE_TAC THEN
  ASM_CASES_TAC (mk_eq(s2n_hvck_lenk,
                       mk_binop `(+):num->num->num` s2n_hvck_cs
                         s2n_hvck_pk)) THENL
   [FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th =
      mk_eq(s2n_hvck_lenk,
            mk_binop `(+):num->num->num` s2n_hvck_cs s2n_hvck_pk)))
    THEN
    S2N_HVCK_SEQUENCE_TAC `pc + 0x414c4` s2n_hvck_R THEN CONJ_TAC THENL
     [ASM_CASES_TAC (mk_eq(`word (pc + 1017488):int64`,s2n_hvck_kcvi))
      THENL
       [S2N_HVCK_KHPATH_TAC "none";
        FIRST_ASSUM(ASSUME_TAC o EQF_INTRO o GSYM) THEN
        ASM_CASES_TAC `bit 0 ((kfirst:num->byte) m2)` THENL
         [S2N_HVCK_KHPATH_TAC "kf"; S2N_HVCK_KHPATH_TAC "ef"]];
      S2N_HVCK_RFREE_TAC];
    S2N_HVCK_C0_TAC THEN S2N_HVCK_INVF_TAC THEN S2N_HVCK_KEEP_TAC THEN
    S2N_HVCK_KMISMATCH_TAC];;

(* Facts for the main loop, before ENSURES_WHILE_UP_TAC *)
let S2N_HVCK_C2_SETUP_TAC =
  S2N_HVCK_MP_COND_TAC `~(ep:int64 = word 0)` THEN
  ABBREV_TAC `kav = \j. ~((kg:num->int64) j = word 0) /\
                       ~((kcv:num->int64) j = word 0) /\
                       ~((kkm:num->int64) j = word 0) /\
                       ~((knid:num->int32) j = word 0)` THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  S2N_HVCK_PRESERVED_TAC THEN
  W(fun (asl,w) ->
    let c = rand w in
    let c0 = s2n_hvck_drop_regions c in
    S2N_HVCK_FRAME_TAC "frame0" c0 s2n_hvck_five THEN
    S2N_HVCK_FRAME_TAC "frame" c s2n_hvck_all_regions THEN
    S2N_HVCK_NJK_TAC "nj0" "nk0" s2n_hvck_five THEN
    S2N_HVCK_NJK_TAC "nj" "nk" s2n_hvck_all_regions THEN
    S2N_HVCK_KEEPJ_TAC c0 c THEN
    S2N_HVCK_HKEEP_SETUP_GEN_TAC "keepHL" (K c0) s2n_hvck_five) THEN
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
   [MP_TAC(ISPEC `es:(int16#byte list)list` S2N_HVCK_COUNT) THEN
    MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) - 2 = LENGTH(tls_list tls_key_share_entry
         (es:(int16#byte list)list)) + LENGTH(t:byte list)`;
      `LENGTH(l:byte list) - 2 = n`; `n < 65536`] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_HVCK_SP_FACTS_TAC [3420; 3422; 3424; 3432; 3456; 3496; 3504] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `3296`] S2N_HVCK_SP_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  SUBGOAL_THEN `3200 <= val(word_add stackpointer (word 3296):int64)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `3296 <= val(word_add stackpointer (word 3296):int64)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 648):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HVCK_ADD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

(* The iteration for the entry i: the entry and the ECC preferences, the    *)
(* curves, the hybrid groups                                                *)
let S2N_HVCK_S1SEG_TAC =
  S2N_HVCK_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_HVCK_ENTRY_FACTS_TAC "s0" `i:num` `cur:int32` THEN
  S2N_HVCK_S1_TAC 0 `cur:int32` `FST(EL i (es:(int16#byte list)list))`
    `SND(EL i (es:(int16#byte list)list))` THEN
  ARM_STEPS_TAC s2n_hvck_ex (46--48) THEN
  S2N_PC_TAC[VAL_EQ_0] THEN S2N_HVCK_B16_TAC "s48" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HVCK_ZX_ZX_16; WORD_ADD_0;
    MP (SPEC `i:num` S2N_HVCK_COUNT_STEP) (ASSUME `i + 1 < 65536`)]) THEN
  S2N_FINAL_TAC;;

let S2N_HVCK_KEMSEG_TAC =
  (S2N_HVCK_EXPRE_TAC THEN
  S2N_HVCK_KEM_SETUP_TAC THEN
  ASM_CASES_TAC `nk = 0` THENL
   [SUBGOAL_THEN `m2 = 0` ASSUME_TAC THENL
     [UNDISCH_TAC `m2 <= nk` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_HVCK_BK0_TAC THEN
    S2N_HVCK_C0_TAC THEN S2N_HVCK_INVF_TAC THEN
    S2N_HVCK_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC s2n_hvck_ex [1] THEN
    S2N_HVCK_RUNSUB_TAC s2n_hvck_kem0_subs [0x414d0; 0x413cc]
      s2n_hvck_kem_thss THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_HVCK_ZX_ZX_16]) THEN
    S2N_FINAL_TAC THEN ASM_REWRITE_TAC[LT_REFL];
    S2N_HVCK_SEQUENCE_TAC `pc + 0x413cc` (s2n_hvck_at s2n_hvck_K `0`)
    THEN CONJ_TAC THENL
     [S2N_HVCK_C0_TAC THEN
      S2N_HVCK_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC s2n_hvck_ex [1] THEN
      S2N_HVCK_RUNSUB_TAC s2n_hvck_kem0_subs [0x414d0; 0x413cc]
        s2n_hvck_kem_thss THEN
      RULE_ASSUM_TAC(REWRITE_RULE[S2N_HVCK_ZX_ZX_16]) THEN
      S2N_FINAL_TAC;
      MATCH_MP_TAC(BETA_RULE(ISPECL
        [`if m2 < nk then m2 else nk - 1`; s2n_hvck_wpK]
        S2N_HVCK_WHILE)) THEN
      CONJ_TAC THENL
       [W(fun (asl,w) ->
          ACCEPT_TAC(S2N_HVCK_FRAME_IDEMPOT_RULE (rhs w)));
        CONJ_TAC] THENL
       [S2N_HVCK_KEM_ITERS_TAC;
        S2N_HVCK_KEM_FINAL_TAC S2N_HVCK_KPARSE_TAC]]]) THEN
  (* the verdicts of the entries so far, for the next iteration, and the    *)
  (* blobs of the entry: the atoms that the paths leave                      *)
  TRY(FIRST [MATCH_MP_TAC S2N_HVCK_VER_STEP THEN ASM_REWRITE_TAC[] THEN
             NO_TAC;
             S2N_HVCK_BK_TAC]);;

let S2N_HVCK_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN S2N_HVCK_EXPRE_TAC THEN
  S2N_HVCK_BODY_SETUP_TAC THEN
  S2N_HVCK_SEQUENCE_TAC `pc + 0x41294` s2n_hvck_B1 THEN CONJ_TAC THENL
   [S2N_HVCK_C0_TAC THEN S2N_HVCK_S1SEG_TAC;
    S2N_HVCK_SEQUENCE_TAC `pc + 0x41350` s2n_hvck_B2 THEN CONJ_TAC THENL
     [S2N_HVCK_C0_TAC THEN S2N_HVCK_ECC_TAC;
      S2N_HVCK_KEMSEG_TAC]];;

let S2N_HVCK_EXIT_TAC =
  S2N_HVCK_EXPRE_TAC THEN S2N_HVCK_C0_TAC THEN
  S2N_HVCK_RESPOST_TAC [`hh:H`; `mm:num`; `cb1:num`; `cb2:num`;
                           `cb3:num`; `ce:int64`; `kce:int64`] THEN
  S2N_HVCK_KEEP_GEN_TAC "keepHL" THEN
  S2N_HVCK_EXIT_FACTS_TAC THEN
  ASM_CASES_TAC `t:byte list = []` THENL
   [S2N_HVCK_EXIT_END_TAC;
    S2N_HVCK_EXIT_REST_TAC THEN S2N_HVCK_EXIT_REST_PATHS_TAC];;

let S2N_HVCK_C2_TAC =
  S2N_HVCK_C2_SETUP_TAC THEN
  S2N_HVCK_WHILE_UP_TAC `LENGTH(es:(int16#byte list)list)` `pc + 0x411f0`
    `pc + 0x414d0` s2n_hvck_INV THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    S2N_HVCK_ENTRY_TAC;
    S2N_HVCK_BODY_TAC;
    S2N_HVCK_BACK_TAC;
    S2N_HVCK_EXIT_TAC];;

let S2N_HVCK_CASE_C_TAC =
  S2N_HVCK_C_SETUP_TAC THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_HVCK_C1_PATH_TAC; ALL_TAC] THEN
  S2N_HVCK_MP_COND_TAC `~(config:int64 = word 0)` THEN
  ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    S2N_HVCK_C1_PATH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `policy = if override = word 0 then cpolicy else override:int64`
  THEN ASM_REWRITE_TAC[] THEN
  S2N_HVCK_MP_COND_TAC
   `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` THEN
  ASM_CASES_TAC `ep:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_HVCK_C1_PATH_TAC; S2N_HVCK_C2_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_HVCK_INTRO_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_HVCK_NULL_CONN_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `extension:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_HVCK_NULL_EXT_TAC; ALL_TAC] THEN
  S2N_HVCK_START_TAC THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN ASM_REWRITE_TAC[] THENL
   [S2N_HVCK_SHORT_TAC; ALL_TAC] THEN
  S2N_HVCK_LEN_TAC THEN S2N_HVCK_DECOMPOSE_TAC THEN
  ASM_CASES_TAC `es:(int16#byte list)list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_CASES_TAC `t:byte list = []` THENL
     [S2N_HVCK_CASE_A_TAC; S2N_HVCK_CASE_B_TAC];
    S2N_HVCK_CASE_C_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem with the contracts of the callees discharged by the lemmas of *)
(* s2n_client_key_share_callees_proof.ml (the callees' stacks of 3072 bytes  *)
(* plus their own frames).                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HVCK_STACK_TAC n k lemma =
  GEN_REWRITE_TAC ONCE_DEPTH_CONV
   [ARITH_RULE(mk_eq(mk_small_numeral n,
                     mk_binop `(+):num->num->num` (mk_small_numeral(n - k))
                       (mk_small_numeral k)))] THEN
  MATCH_MP_TAC lemma THEN
  REPEAT(W(fun (asl,w) ->
    if is_exists w then EXISTS_TAC(fst(dest_exists w)) else NO_TAC)) THEN
  ASM_REWRITE_TAC[];;

let S2N_CLIENT_KEY_SHARE_RECV_HVC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
  (S2N_CLIENT_KEY_SHARE_RECV_HVC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC
   S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT THEN
  REPEAT(W(fun (asl,w) ->
    if is_exists w then EXISTS_TAC(fst(dest_exists w)) else NO_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_KS_READ_POINT_CONTRACT_GCC13_O2 THEN
         ASM_REWRITE_TAC[];
         S2N_HVCK_STACK_TAC 3120 48 S2N_KS_PARSE_POINT_CONTRACT_GCC13_O2;
         S2N_HVCK_STACK_TAC 3120 48 S2N_KS_PARSE_POINT_VC_CONTRACT_GCC13_O2;
         S2N_HVCK_STACK_TAC 3104 32 S2N_KS_PARAMS_FREE_CONTRACT_GCC13_O2;
         S2N_HVCK_STACK_TAC 3296 224 S2N_KS_KEM_RECV_CONTRACT_GCC13_O2;
         S2N_HVCK_STACK_TAC 3184 112 S2N_KS_KEM_FREE_CONTRACT_GCC13_O2]);;
