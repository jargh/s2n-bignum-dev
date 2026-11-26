(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_server_name_parse_spec.ml: the paths   *)
(* of the code for a NULL stuffer, the failures of the three reads of        *)
(* numbers, the three checks (S2N_ERR_SAFETY: the length of the list, the    *)
(* type of the first name, the length of the host name) and the success (the *)
(* host name taken by s2n_stuffer_raw_read and the blob set by               *)
(* s2n_blob_init), split before the simulation by the conditions of the      *)
(* decoder computed in sublists of l.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_server_name_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_server_name_parse"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Sublists and memory (as in s2n_recv_supported_sig_scheme_list_proof.ml),  *)
(* and the decoder for the cases of the code.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_SERVER_NAME_PARSE_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_CLIENT_SERVER_NAME_PARSE_SUB_LIST_APPEND_LEFT = prove
 (`!(l1:A list) l2 k m.
     k + m <= LENGTH l1 ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k,m) l1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC; CONS_11] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_PARSE_SPLIT3 = prove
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

let S2N_CLIENT_SERVER_NAME_PARSE_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n k m.
     k + m <= n /\ j + n <= LENGTH l
     ==> SUB_LIST(k,m) (SUB_LIST(j,n) l) = SUB_LIST(j + k,m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `j:num`; `n:num`]
    S2N_CLIENT_SERVER_NAME_PARSE_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,j) (l:A list)) = j /\
                LENGTH(SUB_LIST(j,n) (l:A list)) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o
    LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[S2N_CLIENT_SERVER_NAME_PARSE_SUB_LIST_APPEND_RIGHT] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_PARSE_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[]);;

let S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_CLIENT_SERVER_NAME_PARSE_SPLIT3) THEN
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
  REWRITE_TAC[S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND;
              S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_CLIENT_SERVER_NAME_PARSE_BYTEREVERSE = prove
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

let S2N_CLIENT_SERVER_NAME_PARSE_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_CLIENT_SERVER_NAME_PARSE_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_CLIENT_SERVER_NAME_PARSE_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_SUB th)
    THEN
    ASSUME_TAC(MATCH_MP S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_LENGTH
      (CONJUNCT1 th)) THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_CLIENT_SERVER_NAME_PARSE_LENGTH_EQ_2;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_CLIENT_SERVER_NAME_PARSE_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES;
              S2N_CLIENT_SERVER_NAME_PARSE_BYTEREVERSE] THEN
  ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_PARSE_READ16 = prove
 (`!(bdata:int64) rc m l k s.
     read (memory :> bytelist(word_add bdata (word rc),m)) s = l /\ k + 2 <= m
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add bdata (word(rc + k)))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(rc + k)) =
                         word_add (word_add bdata (word rc)) (word k)`] THEN
  MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_PARSE_BYTES16 THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

let S2N_CLIENT_SERVER_NAME_PARSE_ZX16 = prove
 (`!n. n < 65536
       ==> word_zx(word_zx(word_zx(word n:int16):int32):int64):int32 =
           word n /\
           word_zx(word_zx(word n:int16):int32):int64 = word n /\
           val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 16 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_PARSE_VAL_ADD = prove
 (`!(x:int32) k.
     val x + k < 2 EXP 32 ==> val(word_add x (word k)) = val x + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_CLIENT_SERVER_NAME_PARSE_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CLIENT_SERVER_NAME_PARSE_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_CLIENT_SERVER_NAME_PARSE_READ8 = prove
 (`!(bdata:int64) rc m l k s.
     read (memory :> bytelist(word_add bdata (word rc),m)) s = l /\ k < m
     ==> read (memory :> bytes8(word_add bdata (word(rc + k)))) s = EL k l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(rc + k)) =
                         word_add (word_add bdata (word rc)) (word k)`] THEN
  MP_TAC(SPECL [`word_add (bdata:int64) (word rc)`; `m:num`; `l:byte list`;
                `k:num`; `1`; `s:armstate`]
    S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_LENGTH) THEN
  ASM_REWRITE_TAC[SUB_LIST_1] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[num_of_bytelist; MULT_CLAUSES; ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[WORD_VAL]);;

let S2N_CLIENT_SERVER_NAME_PARSE_GET_UINT2 = prove
 (`!l:byte list. 2 <= LENGTH l
       ==> tls_get_uint 2 l =
           SOME(tls_num(SUB_LIST(0,2) l),SUB_LIST(2,LENGTH l - 2) l)`,
  SIMP_TAC[tls_get_uint; tls_get_bytes; tls_bind]);;

let S2N_CLIENT_SERVER_NAME_PARSE_SUB_LIST_CONS = prove
 (`!(l:A list) k.
     k < LENGTH l
     ==> SUB_LIST(k,LENGTH l - k) l =
         CONS (EL k l) (SUB_LIST(k + 1,LENGTH l - (k + 1)) l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(l:A list) - k = 1 + (LENGTH l - (k + 1))`
   SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[SUB_LIST_SPLIT; SUB_LIST_1; APPEND]);;

let S2N_CLIENT_SERVER_NAME_PARSE_DECODE = prove
 (`!l. s2n_get_server_name_gcc13_O2 l =
       if LENGTH l < 2 then NONE
       else if LENGTH l < 2 + tls_num(SUB_LIST(0,2) l) then NONE
       else if LENGTH l < 3 then NONE
       else if ~(EL 2 l = word 0) then NONE
       else if LENGTH l < 5 then NONE
       else if LENGTH l < 5 + tls_num(SUB_LIST(3,2) l) then NONE
       else SOME(SUB_LIST(5,tls_num(SUB_LIST(3,2) l)) l,
                 SUB_LIST(5 + tls_num(SUB_LIST(3,2) l),
                          LENGTH l - (5 + tls_num(SUB_LIST(3,2) l))) l)`,
  let ssth = S2N_CLIENT_SERVER_NAME_PARSE_SUB_LIST_SUB_LIST
  and u2th = S2N_CLIENT_SERVER_NAME_PARSE_GET_UINT2 in
  GEN_TAC THEN REWRITE_TAC[s2n_get_server_name_gcc13_O2] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[tls_get_uint; tls_get_bytes; GSYM NOT_LT; tls_bind];
    ALL_TAC] THEN
  ASM_SIMP_TAC[u2th; GSYM NOT_LT; tls_bind] THEN
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 2) ==> (l - 2 < n <=> l < 2 + n)`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 3` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `SUB_LIST(2,LENGTH l - 2) (l:byte list) = []`
     SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
      REWRITE_TAC[tls_get_u8; tls_bind]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:byte list`; `2`]
    S2N_CLIENT_SERVER_NAME_PARSE_SUB_LIST_CONS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tls_get_u8; NOT_CONS_NIL; HD; TL; tls_bind; ARITH] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tls_get_vector] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 5` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[tls_get_uint; tls_get_bytes; LENGTH_SUB_LIST] THEN
    COND_CASES_TAC THEN REWRITE_TAC[tls_bind] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) u2th o lhand o lhand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
                  DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tls_bind; LE_0] THEN
  SUBGOAL_THEN
   `SUB_LIST(0,2) (SUB_LIST(3,LENGTH l - 3) l) = SUB_LIST(3,2) (l:byte list) /\
    SUB_LIST(2,LENGTH(SUB_LIST(3,LENGTH l - 3) l) - 2)
            (SUB_LIST(3,LENGTH l - 3) l) =
    SUB_LIST(5,LENGTH l - 5) l`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN CONJ_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ssth o lhand o snd) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_num(SUB_LIST(3,2) (l:byte list)) <= 65535`
   (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPEC `SUB_LIST(3,2) (l:byte list)` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN
    SUBGOAL_THEN `MIN 2 (LENGTH(l:byte list) - 3) = 2` SUBST1_TAC THENL
     [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[tls_get_bytes; LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  COND_CASES_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  TRY(ASM_ARITH_TAC) THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ssth o lhand o snd) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_PARSE_BUF_NONZERO = prove
 (`!sp:int64.
     aligned 16 (word_add sp (word 160))
     ==> ~(word_add sp (word 155) = word 0) /\
         ~(word_add sp (word 156) = word 0) /\
         ~(word_add sp (word 158) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 160):int64)` THENL
   [SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 160) =
                          word_add (word_add sp (word 155)) (word 5)`);
    SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 160) =
                          word_add (word_add sp (word 156)) (word 4)`);
    SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 160) =
                          word_add (word_add sp (word 158)) (word 2)`)] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_CLIENT_SERVER_NAME_PARSE_PTR = prove
 (`!(bdata:int64) k m.
     ~(bdata = word 0) /\ val bdata + m < 2 EXP 64 /\ k <= m
     ==> ~(word_add bdata (word k) = word 0) /\
         val(word_add bdata (word k)) = val bdata + k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add bdata (word k):int64) = val bdata + k`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
  UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_PARSE_VAL_ADD3 = prove
 (`!(rc:int32) (wc:int32).
     val rc + 5 <= val wc
     ==> val(word_add rc (word 2)) = val rc + 2 /\
         val(word_add (word_add rc (word 2)) (word 1)) = val rc + 3 /\
         val(word_add (word_add (word_add rc (word 2)) (word 1)) (word 2)) =
         val rc + 5`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add rc (word 2):int32) = val rc + 2` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_PARSE_VAL_ADD THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (word_add rc (word 2)) (word 1):int32) =
                val rc + 3` ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand)
      S2N_CLIENT_SERVER_NAME_PARSE_VAL_ADD o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    S2N_CLIENT_SERVER_NAME_PARSE_VAL_ADD o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_CLIENT_SERVER_NAME_PARSE_HI_LEMMA =
  S2N_WORD_HI_LEMMA;;

let S2N_CLIENT_SERVER_NAME_PARSE_NUM2 = prove
 (`!(l:byte list) k. tls_num(SUB_LIST(k,2) l) < 65536`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `SUB_LIST(k,2) (l:byte list)` TLS_NUM_BOUND) THEN
  MATCH_MP_TAC(ARITH_RULE `b <= c ==> a < b ==> a < c`) THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `256 EXP 2` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV] THEN
  REWRITE_TAC[LE_EXP; LENGTH_SUB_LIST] THEN ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_PARSE_CURSOR = prove
 (`!(l:byte list) k (rc:int32) (wc:int32).
     LENGTH l = val wc - val rc /\ val rc <= val wc /\ k <= val wc - val rc
     ==> word(val wc - LENGTH(SUB_LIST(k,val wc - val rc - k) l)):int32 =
         word(val rc + k)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_PARSE_ZXB = prove
 (`!b:byte. (word_zx b:int32 = word 0 <=> b = word 0) /\
            (val(word_zx b:int32) = 0 <=> b = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ZX_GEN; DIMINDEX_8;
                           DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 2 EXP 8 ==> x < 2 EXP 32`]);;

let S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_SUB5 = prove
 (`!(bdata:int64) rc m l len s.
     read (memory :> bytelist(word_add bdata (word rc),m)) s = l /\
     5 + len <= m
     ==> read (memory :> bytelist(word_add bdata (word(rc + 5)),len)) s =
         SUB_LIST(5,len) l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(rc + 5)) =
                         word_add (word_add bdata (word rc)) (word 5)`] THEN
  MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_SUB THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof. In each case the postcondition is first reduced with the       *)
(* decoder, and the conditions of the branches are assumptions in the forms  *)
(* of the simulation (the cursors after the reads are rc + 2, rc + 3 and     *)
(* rc + 5).                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and ru = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and r8 = sim S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rr = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bi = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let ru_args =
   [`stuffer:int64`; `read X1 s`; `read (memory :> bytes64 stuffer) s`;
    `read (memory :> bytes32(word_add stuffer (word 8))) s`;
    `read (memory :> bytes32(word_add stuffer (word 24))) s`;
    `read (memory :> bytes32(word_add stuffer (word 28))) s`;
    `read (memory :> bytes16(word_add (read (memory :> bytes64 stuffer) s)
       (word(val(read (memory :> bytes32(word_add stuffer (word 24)))
                      s))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and r8_args =
   [`stuffer:int64`; `read X1 s`; `read (memory :> bytes64 stuffer) s`;
    `read (memory :> bytes32(word_add stuffer (word 8))) s`;
    `read (memory :> bytes32(word_add stuffer (word 24))) s`;
    `read (memory :> bytes32(word_add stuffer (word 28))) s`;
    `read (memory :> bytes8(word_add (read (memory :> bytes64 stuffer) s)
       (word(val(read (memory :> bytes32(word_add stuffer (word 24)))
                      s))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and rr_args =
   [`stuffer:int64`; `word len:int32`; `read (memory :> bytes64 stuffer) s`;
    `read (memory :> bytes32(word_add stuffer (word 24))) s`;
    `read (memory :> bytes32(word_add stuffer (word 28))) s`;
    `read (memory :> bytes8(word_add stuffer (word 36))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and bi_args =
   [`blob:int64`; `read X1 s`; `word len:int32`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let hi_n =
    `val(word_sub wc (word_add rc (word 2)):int32) < val(word n:int32)`
  and hi_len =
    `val(word_sub wc (word_add rc (word 5)):int32) < val(word len:int32)` in
  (* Facts about the words of n and len, from the arithmetic             *)
  let nval_tac =
    MP_TAC(SPEC `n:num` S2N_CLIENT_SERVER_NAME_PARSE_ZX16) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC `len:num` S2N_CLIENT_SERVER_NAME_PARSE_ZX16) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC
  and val_add_tac =
    MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_PARSE_VAL_ADD THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC
  and wreg_tac sname reg =
    let s = mk_var(sname,`:armstate`) in
    SUBGOAL_THEN (list_mk_comb(`(=):int32->int32->bool`,
     [list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                   [reg;s]); `word len:int32`])) ASSUME_TAC THENL
     [SUBGOAL_THEN
       `word_zx(word len:int64):int32 = word len /\
        word_zx(word len:int16):int32 = word len`
       STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16; DIMINDEX_64] THEN
        SUBGOAL_THEN `len MOD 2 EXP 16 = len /\ len MOD 2 EXP 64 = len`
         (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
        UNDISCH_TAC `len < 65536` THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
      ALL_TAC]
  and zx_tac v =
    SUBGOAL_THEN (subst [v,`v:num`]
     `word_zx(word_zx(word_zx(word v:int16):int32):int64):int32 = word v /\
      word_zx(word_zx(word v:int16):int32):int64 = word v`)
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; WORD_ZX_ZX_32_64])) THENL
     [MP_TAC(SPEC v S2N_CLIENT_SERVER_NAME_PARSE_ZX16) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] in
  (* The first read of n and its comparison with the bytes left          *)
  let pprefix =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--8) THEN ru ru_args 9 THEN
    SUBGOAL_THEN `word_bytereverse(read (memory :> bytes16
       (word_add bdata (word(val(rc:int32))))) s9):int16 = word n`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
      EXPAND_TAC "n" THEN
      MP_TAC(SPECL [`bdata:int64`; `val(rc:int32)`;
        `val(wc:int32) - val(rc:int32)`; `l:byte list`; `0`; `s9:armstate`]
        S2N_CLIENT_SERVER_NAME_PARSE_READ16) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(val(wc:int32) < val(rc:int32) + 2)`;
        `val(rc:int32) <= val(wc:int32)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (10--14) THEN zx_tac `n:num` THEN
    ARM_STEPS_TAC ex [15] THEN S2N_PC_TAC[S2N_WORD_HI_LEMMA]
  (* The type of the first name, read by s2n_stuffer_read_uint8         *)
  and type_tac =
    SUBGOAL_THEN
     `read (memory :> bytes8(word_add bdata (word(val(rc:int32) + 2)))) s20 =
      EL 2 (l:byte list)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_PARSE_READ8 THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `~(val(wc:int32) - val(rc:int32) < 3)` THEN ARITH_TAC;
      ALL_TAC]
  (* The length len of the host name and its comparison                 *)
  and len_tac =
    SUBGOAL_THEN `word_bytereverse(read (memory :> bytes16
       (word_add bdata (word(val(rc:int32) + 3)))) s28):int16 = word len`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
      EXPAND_TAC "len" THEN
      MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_PARSE_READ16 THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `~(val(wc:int32) - val(rc:int32) < 5)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (29--33) THEN zx_tac `len:num` THEN
    ARM_STEPS_TAC ex [34] THEN S2N_PC_TAC[S2N_WORD_HI_LEMMA]
  and odata = REWRITE_RULE[] s2n_server_name_out_of_data_gcc13_O2 in
  let mid1 =
    pprefix THEN ARM_STEPS_TAC ex (16--19) THEN r8 r8_args 20 THEN type_tac in
  let mid2 =
    mid1 THEN ARM_STEPS_TAC ex (21--27) THEN ru ru_args 28 THEN len_tac in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `blob:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`; `l:byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 160 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN MP_TAC rest) THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_CLIENT_SERVER_NAME_PARSE_BUF_NONZERO)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer: the error of s2n_stuffer_read_uint16 *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--8) THEN ru ru_args 9 THEN
    ARM_STEPS_TAC ex (10--14) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64` ASSUME_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  S2N_CLIENT_SERVER_NAME_PARSE_PURE_TAC
   `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_LENGTH)) THEN
  MP_TAC(SPEC `l:byte list` S2N_CLIENT_SERVER_NAME_PARSE_DECODE) THEN
  DISCH_TAC THEN
  ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
  ABBREV_TAC `len = tls_num(SUB_LIST(3,2) (l:byte list))` THEN
  SUBGOAL_THEN `n < 65536 /\ len < 65536` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["n"; "len"] THEN
    REWRITE_TAC[S2N_CLIENT_SERVER_NAME_PARSE_NUM2];
    ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 2` THENL
   [(* Fewer than 2 bytes: the first s2n_stuffer_read_uint16 fails *)
    SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 2` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[odata] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--8) THEN ru ru_args 9 THEN
    ARM_STEPS_TAC ex (10--14) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 2) /\
                val(word_add rc (word 2):int32) = val rc + 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; val_add_tac]; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 2 + n` THENL
   [(* The list is longer than the bytes left *)
    SUBGOAL_THEN hi_n ASSUME_TAC THENL [nval_tac; ALL_TAC] THEN
    ASM_REWRITE_TAC[odata] THEN pprefix THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 16 THEN ARM_STEPS_TAC ex (44--47) THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(mk_neg hi_n,`val(rc:int32) + 2 <= val(wc:int32)`))
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN nval_tac; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 3` THENL
   [(* No byte for the type: s2n_stuffer_read_uint8 fails *)
    SUBGOAL_THEN `val(wc:int32) < (val(rc:int32) + 2) + 1` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[odata] THEN
    pprefix THEN ARM_STEPS_TAC ex (16--19) THEN r8 r8_args 20 THEN
    ARM_STEPS_TAC ex (21--25) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < (val(rc:int32) + 2) + 1) /\
                val(rc:int32) + 3 <= val(wc:int32) /\
                val(word_add rc (word 3):int32) = val rc + 3`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN val_add_tac; ALL_TAC] THEN
  ASM_CASES_TAC `EL 2 (l:byte list) = word 0` THENL
   [ALL_TAC;
    (* The first name is not a host name *)
    ASM_REWRITE_TAC[odata] THEN mid1 THEN ARM_STEPS_TAC ex (21--23) THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CLIENT_SERVER_NAME_PARSE_ZXB] THEN
    S2N_JOINED_ERROR_REPORT_TAC (ex,cs) 24 THEN ARM_STEPS_TAC ex (53--56) THEN
    S2N_FINAL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 5` THENL
   [(* No 2 bytes for the length of the host name *)
    SUBGOAL_THEN `val(wc:int32) < (val(rc:int32) + 3) + 2` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[odata] THEN
    mid1 THEN ARM_STEPS_TAC ex (21--27) THEN ru ru_args 28 THEN
    ARM_STEPS_TAC ex (29--33) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < (val(rc:int32) + 3) + 2) /\
                val(rc:int32) + 5 <= val(wc:int32) /\
                val(word_add rc (word 5):int32) = val rc + 5`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN val_add_tac; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 5 + len` THENL
   [(* The host name is longer than the bytes left *)
    SUBGOAL_THEN hi_len ASSUME_TAC THENL [nval_tac; ALL_TAC] THEN
    ASM_REWRITE_TAC[odata] THEN
    mid2 THEN S2N_JOINED_ERROR_REPORT_TAC (ex,cs) 35 THEN
    ARM_STEPS_TAC ex (64--67) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The host name h is taken and the blob set *)
  SUBGOAL_THEN (mk_neg hi_len) ASSUME_TAC THENL [nval_tac; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(val(wc:int32) < (val(rc:int32) + 5) + val(word len:int32))`
   ASSUME_TAC THENL [nval_tac; ALL_TAC] THEN
  SUBGOAL_THEN `5 + len <= val(wc:int32) - val(rc:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`l:byte list`; `5 + len`; `rc:int32`; `wc:int32`]
    S2N_CLIENT_SERVER_NAME_PARSE_CURSOR) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`bdata:int64`; `val(rc:int32) + 5`; `val(bsize:int32)`]
    S2N_CLIENT_SERVER_NAME_PARSE_PTR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
                  DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(5,len) (l:byte list)) = len`
   (fun th -> ASM_REWRITE_TAC[th; odata; option_DISTINCT;
                              S2N_CLIENT_SERVER_NAME_PARSE_UNWIND]) THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  mid2 THEN ARM_STEPS_TAC ex (35--36) THEN wreg_tac "s36" `W1` THEN
  rr rr_args 37 THEN ARM_STEPS_TAC ex (38--39) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (40--42) THEN wreg_tac "s42" `W2` THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add bdata (word(val(rc:int32) + 5)),len))
         s42 = SUB_LIST(5,len) (l:byte list)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_PARSE_BYTELIST_SUB5 THEN
    EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  bi bi_args 43 THEN ARM_STEPS_TAC ex (44--49) THEN S2N_FINAL_TAC THEN
  TRY(REWRITE_TAC[WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE));;
