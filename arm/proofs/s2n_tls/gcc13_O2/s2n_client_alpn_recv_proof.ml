(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_alpn_recv_spec.ml: the paths for a     *)
(* NULL conn or config (the error of s2n_connection_get_protocol_preferences)*)
(* an empty server's list, fewer than 2 bytes (the error of                  *)
(* s2n_stuffer_read_uint16), a list ignored, and the list taken, for the     *)
(* three outcomes of s2n_select_server_preference_protocol. The cases are    *)
(* split before the simulation, with the conditions of the branches as       *)
(* assumptions in the forms that the simulation produces. The lemmas about   *)
(* the bytes are those of s2n_client_server_name_parse_proof.ml.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_alpn_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_ALPN_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_alpn_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Sublists and byte lists in memory, and the 16-bit length at the read      *)
(* cursor.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CALPN_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_CALPN_SUB_LIST_APPEND_LEFT = prove
 (`!(l1:A list) l2 k m.
     k + m <= LENGTH l1 ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k,m) l1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC; CONS_11] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_CALPN_SPLIT3 = prove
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

let S2N_CALPN_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n k m.
     k + m <= n /\ j + n <= LENGTH l
     ==> SUB_LIST(k,m) (SUB_LIST(j,n) l) = SUB_LIST(j + k,m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `j:num`; `n:num`]
    S2N_CALPN_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,j) (l:A list)) = j /\
                LENGTH(SUB_LIST(j,n) (l:A list)) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o
    LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[S2N_CALPN_SUB_LIST_APPEND_RIGHT] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_CALPN_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[]);;

let S2N_CALPN_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CALPN_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_CALPN_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_CALPN_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_CALPN_SPLIT3) THEN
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
  REWRITE_TAC[S2N_CALPN_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND;
              S2N_CALPN_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_CALPN_BYTEREVERSE = prove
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

let S2N_CALPN_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_CALPN_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_CALPN_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_CALPN_BYTELIST_SUB th)
    THEN
    ASSUME_TAC(MATCH_MP S2N_CALPN_BYTELIST_LENGTH
      (CONJUNCT1 th)) THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_CALPN_LENGTH_EQ_2;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_CALPN_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES;
              S2N_CALPN_BYTEREVERSE] THEN
  ARITH_TAC);;

let S2N_CALPN_READ16 = prove
 (`!(bdata:int64) rc m l k s.
     read (memory :> bytelist(word_add bdata (word rc),m)) s = l /\ k + 2 <= m
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add bdata (word(rc + k)))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(rc + k)) =
                         word_add (word_add bdata (word rc)) (word k)`] THEN
  MATCH_MP_TAC S2N_CALPN_BYTES16 THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Words: the zero extensions of the length n, the cursor after the length,  *)
(* the pointers in the frame and in the data (not NULL), and the fields of a *)
(* blob copied as 24 bytes.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CALPN_ZX16 = prove
 (`!n. n < 65536
       ==> word_zx(word_zx(word_zx(word n:int16):int32):int64):int32 =
           word n /\
           word_zx(word_zx(word n:int16):int32):int64 = word n /\
           word_zx(word n:int64):int32 = word n /\
           val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 16 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CALPN_VAL_ADD = prove
 (`!(x:int32) k.
     val x + k < 2 EXP 32 ==> val(word_add x (word k)) = val x + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_CALPN_AVAIL = prove
 (`!rc wc:int32 k.
     val rc + k <= val wc /\ k < 2 EXP 32
     ==> val(word_sub wc (word_add rc (word k))) = val wc - (val rc + k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add rc (word k):int32) = val rc + k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]]);;

let S2N_CALPN_PTR = prove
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

let S2N_CALPN_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CALPN_BLOB_FIELDS = prove
 (`!(a:int64) (b:int64) s.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `!c:int64. read (bytes(c,8)) (read memory s) =
                            read (memory :> bytes(c,24)) s MOD 2 EXP (8 * 8)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[bytes32; asword; through; read; READ_COMPONENT_COMPOSE] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!c:int64. read (bytes(word_add c (word 8),4)) (read memory s) =
                (read (memory :> bytes(c,24)) s DIV 2 EXP (8 * 8)) MOD
                2 EXP (8 * 4)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV;
                               READ_BYTES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The decoder for the cases of the code, with n the 2-byte length.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CALPN_DECODE = prove
 (`!l n. 2 <= LENGTH l /\ tls_num(SUB_LIST(0,2) l) = n
         ==> s2n_get_alpn_list_gcc13_O2 l =
             if LENGTH l < 2 + n \/ n <= 2
             then SOME(NONE,SUB_LIST(2,LENGTH l - 2) l)
             else SOME(SOME(SUB_LIST(2,n) l),
                       SUB_LIST(2 + n,LENGTH l - (2 + n)) l)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_get_alpn_list_gcc13_O2; tls_get_uint; tls_get_bytes;
                  tls_bind] THEN
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= l ==> (l - 2 < n <=> l < 2 + n)`] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2 + n` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `n <= 2` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 2 + n) ==> n <= l - 2`; tls_bind] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) S2N_CALPN_SUB_LIST_SUB_LIST o
    lhand o snd) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let S2N_CALPN_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_CALPN_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_CALPN_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CALPN_UNWIND1 = prove
 (`!P (a:A). (!x. SOME a = SOME x ==> P x) <=> P a`,
  REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_CALPN_CURSOR = prove
 (`!(l:byte list) k (rc:int32) (wc:int32).
     LENGTH l = val wc - val rc /\ val rc <= val wc /\ k <= val wc - val rc
     ==> word(val wc - LENGTH(SUB_LIST(k,val wc - val rc - k) l)):int32 =
         word(val rc + k)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_CALPN_WADD = prove
 (`!(rc:int32) k. word(val rc + k):int32 = word_add rc (word k)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_CALPN_WADD2 = prove
 (`!(rc:int32) n. word(val rc + 2 + n):int32 = word_add rc (word(2 + n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_CALPN_CARRY2 = prove
 (`!x:int32. &(val x) - &2:int = &(val(word_sub x (word 2))) <=> 2 <= val x`,
  GEN_TAC THEN MP_TAC(ISPECL [`x:int32`; `word 2:int32`] NOCARRY_WORD_SUB) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_CALPN_ZERO2 = prove
 (`!x:int32. val(word_sub x (word 2)) = 0 <=> val x = 2`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

(* The address folding word_add (word_add x (word a)) (word b) =             *)
(* word_add x (word(a + b)) for numerals a and b.                            *)

let S2N_CALPN_FOLD_CONV tm =
  match tm with
    Comb(Comb(Const("word_add",_),
              Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),a))),
         Comb(Const("word",_),b)) when is_numeral a && is_numeral b ->
      (REWR_CONV(GSYM WORD_ADD_ASSOC) THENC
       RAND_CONV(REWR_CONV(GSYM WORD_ADD) THENC RAND_CONV NUM_ADD_CONV)) tm
  | _ -> failwith "S2N_CALPN_FOLD_CONV";;

(* ------------------------------------------------------------------------- *)
(* The simulation. The PC of the current state, and the resolution of a      *)
(* branch that the simulation leaves as a conditional (failing if there is   *)
(* none, or if it cannot be resolved), so that REPEAT terminates.            *)
(* ------------------------------------------------------------------------- *)

let S2N_CALPN_PCV (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try rhs(concl(snd(find (fun (_,th) ->
        is_eq(concl th) && lhand(concl th) = pct) asl)))
  with Failure _ -> `T`;;

let S2N_CALPN_BRANCH_TAC ths =
  W(fun g -> if is_cond(S2N_CALPN_PCV g) then S2N_PC_TAC ths else
             FAIL_TAC "no branch") THEN
  W(fun g -> if is_cond(S2N_CALPN_PCV g) then FAIL_TAC "unresolved branch"
             else ALL_TAC);;

(* The 2-byte length read by s2n_stuffer_read_uint16, as the number n        *)

let S2N_CALPN_LEN_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (subst [s,`s:armstate`]
      `word_bytereverse(read (memory :> bytes16
         (word_add bdata (word(val(rc:int32))))) s):int16 = word n`)
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
      EXPAND_TAC "n" THEN
      MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
        `val(wc:int32) - val(rc:int32)`; `l:byte list`; `0`; s]
        S2N_CALPN_BYTES16) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`~(val(wc:int32) < val(rc:int32) + 2)`;
        `val(rc:int32) <= val(wc:int32)`] THEN
      ARITH_TAC;
      ALL_TAC]);;

(* The 32-bit argument n of the callees, in W1 or W2                         *)

let S2N_CALPN_WREG_TAC r =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (subst [s,`s:armstate`; r,`W1:(armstate,int32)component`]
                   `read W1 s = word n`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `n:num` S2N_CALPN_ZX16) THEN
      ASM_SIMP_TAC[];
      ALL_TAC]);;

(* The run, with the calls of the callees: the server's list at p, and osz   *)
(* the size of the connection's list (osize, or psize when they are the      *)
(* same field)                                                               *)

let S2N_CALPN_RUN_TAC p osz =
  let ex = S2N_CLIENT_ALPN_RECV_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and gp = sim
    S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ru = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rr = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bi = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and si = sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sw = sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ss = sim
    S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let gp_args =
   [`conn:int64`; `read X1 s`; osz; `config:int64`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`]
  and ru_args =
   [`extension:int64`; `read X1 s`; `read (memory :> bytes64 extension) s`;
    `read (memory :> bytes32(word_add extension (word 8))) s`;
    `read (memory :> bytes32(word_add extension (word 24))) s`;
    `read (memory :> bytes32(word_add extension (word 28))) s`;
    `read (memory :> bytes16(word_add (read (memory :> bytes64 extension) s)
       (word(val(read (memory :> bytes32(word_add extension (word 24)))
                      s))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and rr_args =
   [`extension:int64`; `word n:int32`; `bdata:int64`;
    `word_add rc (word 2):int32`; `wc:int32`; `fl:byte`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and bi_args =
   [`word_add stackpointer (word 400):int64`; `read X1 s`; `word n:int32`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and si_args =
   [`word_add stackpointer (word 424):int64`; `read X1 s`; `pblob:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and sw_args =
   [`word_add stackpointer (word 424):int64`; `psize:int32`; `psize:int32`;
    `word 0:int32`; `word 0:int32`;
    `read (memory :> bytes8 (word_add stackpointer (word 460))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and ss_args =
   [`conn:int64`; `word_add stackpointer (word 424):int64`;
    `word_add stackpointer (word 400):int64`; `pdata:int64`; `psize:int32`;
    `word 0:int32`; `word_add (word 0) psize:int32`;
    `read (memory :> bytes8 (word_add stackpointer (word 460))) s`;
    `sv:byte list`; `word_add bdata (word(val(rc:int32) + 2)):int64`;
    `word n:int32`; `SUB_LIST(2,n) (l:byte list)`; `ap:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `mcf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let cur_state (asl,w) = rand w in
  (* The blob of the server's list at p, copied by s2n_stuffer_init       *)
  let pblob_tac =
    W(fun g ->
      let s = cur_state g in
      ABBREV_TAC (mk_eq(`pblob:num`,
        subst [s,`s:armstate`; p,`p:int64`]
         `read (memory :> bytes(p,24)) s`)))
  and fields_tac =
    W(fun g ->
      let s = cur_state g in
      MP_TAC(SPECL [`word_add stackpointer (word 424):int64`; p; s]
        S2N_CALPN_BLOB_FIELDS) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV S2N_CALPN_FOLD_CONV) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC)
  and w1_psize_tac =
    W(fun g ->
      let s = cur_state g in
      SUBGOAL_THEN (subst [s,`s:armstate`] `read W1 s = psize`) ASSUME_TAC
      THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
        ALL_TAC])
  and select_facts_tac =
    W(fun g ->
      let s = cur_state g in
      SUBGOAL_THEN (subst [s,`s:armstate`]
       `read (memory :> bytelist(word_add pdata (word(val(word 0:int32))),
          val(word_add (word 0:int32) psize) - val(word 0:int32))) s = sv /\
        read (memory :> bytelist(word_add bdata (word(val(rc:int32) + 2)),
          val(word n:int32))) s = SUB_LIST(2,n) (l:byte list)`)
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[WORD_ADD_0; VAL_WORD_0; SUB_0] THEN ASM_REWRITE_TAC[];
        ALL_TAC])
  (* The result in W0 as the bottom of X0, which the CMP after it reads   *)
  and w0_tac =
    let ths = [WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    and isw0 t = match t with
        Comb(Comb(Const("read",_),Const("W0",_)),_) -> true
      | _ -> false in
    RULE_ASSUM_TAC(fun th -> let c = concl th in
      if is_eq c && isw0(lhand c) then REWRITE_RULE ths th else th) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_protocol_preferences",
    (fun k -> gp gp_args k);
    layout "s2n_stuffer_read_uint16",
    (fun k -> ru ru_args k THEN TRY S2N_CALPN_LEN_TAC);
    layout "s2n_stuffer_raw_read",
    (fun k -> S2N_CALPN_WREG_TAC `W1` THEN rr rr_args k);
    layout "s2n_blob_init",
    (fun k -> S2N_CALPN_WREG_TAC `W2` THEN bi bi_args k);
    layout "s2n_stuffer_init",
    (fun k -> pblob_tac THEN si si_args k THEN fields_tac);
    layout "s2n_stuffer_skip_write",
    (fun k -> w1_psize_tac THEN sw sw_args k);
    layout "s2n_select_server_preference_protocol",
    (fun k -> select_facts_tac THEN ss ss_args k THEN w0_tac)]);;

let S2N_CALPN_RUNB_TAC p osz =
  let ths = [WORD_ZX_ZX_32_64; VAL_EQ_0] in
  S2N_CALPN_RUN_TAC p osz THEN
  REPEAT(S2N_CALPN_BRANCH_TAC ths THEN S2N_CALPN_RUN_TAC p osz);;

(* The branch on the length n (CMP, CCMP and B.LS)                           *)

let S2N_CALPN_CCMP_TAC =
  MP_TAC(SPEC `n:num` S2N_CALPN_ZX16) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> S2N_PC_TAC(CONJUNCTS th @
    [WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA; S2N_CALPN_CARRY2;
     S2N_CALPN_ZERO2; TAUT `(p /\ ~p) <=> F`]));;

(* The structures in the frame are not NULL                                  *)

let S2N_CALPN_FRAME_TAC =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; `464`; mk_small_numeral k]
      S2N_CALPN_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC)
   [390; 392; 400; 424];;

(* The server's list: the definition of s2n_alpn_prefs_gcc13_O2 reduced,     *)
(* the addresses folded, and its pointer not NULL                            *)

let S2N_CALPN_PREFS_TAC =
  REWRITE_TAC[s2n_alpn_prefs_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV S2N_CALPN_FOLD_CONV) THEN
  STRIP_TAC THEN S2N_CALPN_FRAME_TAC THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> match concl th with
               Comb(Comb(Const("nonoverlapping",_),
                         Comb(Comb(Const(",",_),p),
                              Comb(Const("NUMERAL",_),_))),
                    Comb(Comb(Const(",",_),z),_)) ->
                 z = `word 0:int64` && type_of p = `:int64`
             | _ -> false) asl) in
    let p = rand(rator(lhand(concl th))) in
    MP_TAC(SPECL [p; `24`; `0`] S2N_CALPN_NONZERO) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ARITH] THEN DISCH_TAC) THEN
  S2N_CALPN_VALS_TAC;;

let S2N_CALPN_PRESERVED_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21`;;

let S2N_CALPN_START_TAC = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let s2n_calpn_avail_eq =
  `val(word_sub wc (word_add rc (word 2)):int32) =
   val(wc:int32) - (val(rc:int32) + 2)`;;

let S2N_CALPN_AVAIL_ARITH_TAC =
  FIRST_ASSUM(fun th -> if concl th = s2n_calpn_avail_eq
                        then REWRITE_TAC[th] else NO_TAC) THEN
  S2N_VAL_ARITH_TAC;;

let S2N_CALPN_FORGET_AVAIL_TAC =
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = s2n_calpn_avail_eq));;

(* The connection's list is the server's list: its size osize, read from     *)
(* the same field as psize, is psize (the state is s, as in PURE_TAC)        *)

let S2N_CALPN_SIZES_TAC =
  W(fun (asl,w) ->
    let rd v = snd(find (fun (_,th) -> let c = concl th in
       is_eq c && rhs c = v && is_comb(lhand c) &&
       rand(lhand c) = `s:armstate`) asl) in
    MP_TAC(rd `osize:int32`) THEN MP_TAC(rd `psize:int32`) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The paths with the server's list at p (the connection's list if isconn,   *)
(* whose size osize is then psize, not 0): an empty list, and for a          *)
(* non-empty one fewer than 2 bytes, a list ignored (longer than the bytes   *)
(* left, or at most 2 bytes), and the list taken, for the outcomes of        *)
(* s2n_select_server_preference_protocol.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CALPN_MAIN_TAC isconn p =
  let osz = if isconn then `psize:int32` else `osize:int32` in
  let run = S2N_CALPN_RUNB_TAC p osz
  and start = S2N_CALPN_START_TAC in
  S2N_CALPN_PREFS_TAC THEN S2N_CALPN_PRESERVED_TAC THEN
  (if isconn then
     S2N_CALPN_PURE_TAC `osize:int32 = psize` S2N_CALPN_SIZES_TAC THEN
     FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
       concl th = `osize:int32 = psize`)) THEN
     ASM_REWRITE_TAC[]
   else
     ASM_CASES_TAC `psize:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
      [(* An empty server's list *)
       start THEN run THEN S2N_FINAL_TAC;
       ALL_TAC]) THEN
  SUBGOAL_THEN `~(val(psize:int32) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_IMP_LE o check (fun th ->
    concl th = `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`)) THEN
  S2N_CALPN_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_CALPN_BYTELIST_LENGTH)) THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THENL
   [(* Fewer than 2 bytes: the error of s2n_stuffer_read_uint16 *)
    ASM_REWRITE_TAC[S2N_GET_ALPN_LIST_GCC13_O2_NONE] THEN
    SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 2` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    start THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The length n of the client's list, and the decoder for it *)
  ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
  SUBGOAL_THEN `n < 65536` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_SIMP_TAC[ARITH_RULE
     `~(l < 2) ==> MIN 2 (l - 0) = 2`] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:byte list`; `n:num`] S2N_CALPN_DECODE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 2) /\
                val(word_sub wc (word_add rc (word 2)):int32) =
                val wc - (val rc + 2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC S2N_CALPN_AVAIL THEN CONV_TAC NUM_REDUCE_CONV THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2 + n \/ n <= 2` THEN
  ASM_REWRITE_TAC[S2N_CALPN_UNWIND; option_DISTINCT] THENL
   [(* The list ignored *)
    MP_TAC(SPECL [`l:byte list`; `2`; `rc:int32`; `wc:int32`]
      S2N_CALPN_CURSOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[S2N_CALPN_WADD] THEN
    ASM_CASES_TAC `LENGTH(l:byte list) < 2 + n` THENL
     [SUBGOAL_THEN `val(word_sub wc (word_add rc (word 2)):int32) < n`
      ASSUME_TAC THENL [S2N_CALPN_AVAIL_ARITH_TAC; ALL_TAC];
      SUBGOAL_THEN `n <= 2` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(val(word_sub wc (word_add rc (word 2)):int32) < n) /\
                    (2 <= n <=> n = 2)` STRIP_ASSUME_TAC
      THENL [S2N_CALPN_AVAIL_ARITH_TAC; ALL_TAC]] THEN
    S2N_CALPN_FORGET_AVAIL_TAC THEN
    start THEN run THEN S2N_CALPN_CCMP_TAC THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The list taken *)
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM] o
    check (fun th -> concl th = `~(LENGTH(l:byte list) < 2 + n \/ n <= 2)`))
  THEN REWRITE_TAC[S2N_CALPN_UNWIND1] THEN
  MP_TAC(SPECL [`l:byte list`; `2 + n`; `rc:int32`; `wc:int32`]
    S2N_CALPN_CURSOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[S2N_CALPN_WADD2] THEN
  SUBGOAL_THEN `~(val(word_sub wc (word_add rc (word 2)):int32) < n) /\
                (2 <= n <=> T) /\ (n = 2 <=> F)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [S2N_CALPN_AVAIL_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  S2N_CALPN_FORGET_AVAIL_TAC THEN
  SUBGOAL_THEN `val(word_add rc (word 2):int32) = val rc + 2 /\
                val(word n:int32) = n /\
                val(rc:int32) + 2 + n <= val(wc:int32)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_CALPN_VAL_ADD THEN
      MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_VAL_ARITH_TAC;
      MP_TAC(SPEC `n:num` S2N_CALPN_ZX16) THEN ASM_SIMP_TAC[];
      S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < (val(rc:int32) + 2) + n) /\
                val(rc:int32) + 2 <= val(wc:int32)` STRIP_ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`bdata:int64`; `val(rc:int32) + 2`; `val(bsize:int32)`]
    S2N_CALPN_PTR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `~(val(word_add bdata (word(val(rc:int32) + 2)):int64) = 0)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word 0:int32) <= val(word_add (word 0:int32) psize) /\
    val(word_add (word 0:int32) psize) <= val(psize:int32) /\
    val(word 0:int32) <= val(psize:int32) /\
    ~(val(psize:int32) < val(word 0:int32) + val psize) /\
    val(word_add bdata (word(val(rc:int32) + 2)):int64) +
    val(word n:int32) < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD_0; VAL_WORD_0; LE_0; LE_REFL; ADD_CLAUSES; LT_REFL]
    THEN ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `s2n_alpn_select_gcc13_O2 (LENGTH(sv:byte list)) sv
     (SUB_LIST(2,n) (l:byte list)) = NONE` THEN
  ASM_REWRITE_TAC[] THEN
  (start THEN
   SUBGOAL_THEN
    `read (memory :> bytelist(word_add bdata (word(val(rc:int32) + 2)),n))
          s0 = SUB_LIST(2,n) (l:byte list)` ASSUME_TAC THENL
    [REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(rc + 2)) =
                            word_add (word_add bdata (word rc)) (word 2)`] THEN
     MATCH_MP_TAC S2N_CALPN_BYTELIST_SUB THEN
     EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
     ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
     ALL_TAC] THEN
   run THEN S2N_CALPN_CCMP_TAC THEN run THEN S2N_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run0 = S2N_CALPN_RUNB_TAC `word 0:int64` `osize:int32`
  and preserved = S2N_CALPN_PRESERVED_TAC
  and start = S2N_CALPN_START_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `osize:int32`;
    `config:int64`; `pdata:int64`; `psize:int32`; `sv:byte list`; `ap:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`;
    `l:byte list`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 464 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `mcf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC mcc THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN preserved THEN start THEN run0 THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `osize:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [(* No list of the connection and a NULL config *)
      STRIP_TAC THEN S2N_CALPN_FRAME_TAC THEN S2N_CALPN_VALS_TAC THEN
      preserved THEN start THEN run0 THEN S2N_FINAL_TAC;
      (* The list of the configuration *)
      S2N_CALPN_MAIN_TAC false `word_add config (word 56):int64`];
    (* The list of the connection *)
    S2N_CALPN_MAIN_TAC true `word_add conn (word 4040):int64`]);;
