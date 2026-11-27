(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_cookie_recv_spec.ml: the paths by the  *)
(* tests of conn, of the byte of s2n_in_unit_test, of the extension, and of  *)
(* the bytes left; then, with n the length of the vector (read by            *)
(* s2n_stuffer_read_uint16), the cases of the code, split before the         *)
(* simulation with the conditions of its branches as assumptions in the      *)
(* forms that the simulation produces: n not the size of the cookie, more    *)
(* bytes left than n, fewer, and the comparison by s2n_constant_time_equals  *)
(* (equal or not). The postcondition is reduced in each case first, with     *)
(* the decoder unwound for n (DECODE). The lemmas about the bytes are those  *)
(* of s2n_supported_groups_parse_count_proof.ml.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_cookie_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_COOKIE_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_cookie_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Sublists, byte lists in memory and the 16-bit length at the read cursor.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_COOKIE_RECV_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_CLIENT_COOKIE_RECV_SPLIT3 = prove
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

let S2N_CLIENT_COOKIE_RECV_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CLIENT_COOKIE_RECV_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_CLIENT_COOKIE_RECV_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_CLIENT_COOKIE_RECV_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_CLIENT_COOKIE_RECV_SPLIT3) THEN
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
  REWRITE_TAC[S2N_CLIENT_COOKIE_RECV_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_CLIENT_COOKIE_RECV_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_CLIENT_COOKIE_RECV_BYTEREVERSE = prove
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

let S2N_CLIENT_COOKIE_RECV_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_CLIENT_COOKIE_RECV_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_CLIENT_COOKIE_RECV_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_CLIENT_COOKIE_RECV_BYTELIST_SUB th) THEN
    ASSUME_TAC(MATCH_MP S2N_CLIENT_COOKIE_RECV_BYTELIST_LENGTH (CONJUNCT1 th))
    THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_CLIENT_COOKIE_RECV_LENGTH_EQ_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_CLIENT_COOKIE_RECV_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES;
              S2N_CLIENT_COOKIE_RECV_BYTEREVERSE] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Words: the zero extensions of the length n, the bytes left after the      *)
(* length, the stack buffer (not NULL), and the fact phi of the              *)
(* precondition as an assumption.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_COOKIE_RECV_ZX16 = prove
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

let S2N_CLIENT_COOKIE_RECV_AVAIL = prove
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

let S2N_CLIENT_COOKIE_RECV_BUF_NONZERO = prove
 (`!sp:int64.
     aligned 16 (word_add sp (word 160))
     ==> ~(word_add sp (word 158) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 160):int64)` THEN
  SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 160) =
                        word_add (word_add sp (word 158)) (word 2)`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_CLIENT_COOKIE_RECV_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;


(* ------------------------------------------------------------------------- *)
(* The decoder unwound for the length n; the comparison of n with the size   *)
(* of the cookie; bit 0 of the byte from s2n_in_unit_test; the pointer to    *)
(* the cookie in the data (not NULL); the read cursor at the end.            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_COOKIE_RECV_DECODE = prove
 (`!l c. 2 <= LENGTH l
         ==> (tls_decode s2n_get_cookie_gcc13_O2 l = SOME c <=>
              LENGTH l = 2 + tls_num(SUB_LIST(0,2) l) /\
              SUB_LIST(2,LENGTH l - 2) l = c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TLS_DECODE_EQ_SOME; s2n_get_cookie_gcc13_O2; tls_get_vector;
              tls_get_uint; tls_get_bytes] THEN
  ASM_REWRITE_TAC[tls_bind; LENGTH_SUB_LIST; LE_0; MIN] THEN
  REWRITE_TAC[LE_REFL] THEN
  MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
  ASM_SIMP_TAC[LENGTH_SUB_LIST; ARITH_RULE `2 <= l ==> MIN 2 (l - 0) = 2`]
  THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`tls_num(SUB_LIST(0,2) (l:byte list))`,`n:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `n <= 65535 <=> n < 65536`] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(2,LENGTH l - 2) (l:byte list)) = LENGTH l - 2`
  MP_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`SUB_LIST(2,LENGTH l - 2) (l:byte list)`,`r:byte list`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[option_DISTINCT] THEN
    MATCH_MP_TAC(TAUT `~a ==> ~(a /\ b)`) THEN ASM_ARITH_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; GSYM LENGTH_EQ_NIL; LENGTH_SUB_LIST] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) = 2 + n` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `n = LENGTH(r:byte list)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUB_LIST_LENGTH; SUB_REFL; MIN; LE_REFL;
                ARITH_RULE `(2 + n) - 2 - n = 0`];
    MATCH_MP_TAC(TAUT `~b ==> ~(a /\ b)`) THEN
    REWRITE_TAC[MIN; LE_REFL] THEN ASM_ARITH_TAC]);;

let S2N_CLIENT_COOKIE_RECV_NE = prove
 (`!n (csize:int32). n < 65536
     ==> (val(word_sub (word n:int32) csize) = 0 <=> n = val csize)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WORD_VAL]]);;

let S2N_CLIENT_COOKIE_RECV_BIT0 = prove
 (`!u:byte. bit 0 (word_zx(word_zx u:int64):int32) <=> bit 0 u`,
  REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CLIENT_COOKIE_RECV_P_NONZERO = prove
 (`!(bdata:int64) (bsize:int32) k.
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\ k <= val bsize
     ==> ~(word_add bdata (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ (val(bdata:int64) + k) MOD 2 EXP 64 =
                val bdata + k` (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC]);;

let S2N_CLIENT_COOKIE_RECV_VAL_ADD = prove
 (`!(x:int32) k.
     val x + k < 2 EXP 32 ==> val(word_add x (word k)) = val x + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_CLIENT_COOKIE_RECV_CURSOR = prove
 (`!(rc:int32) (wc:int32) n.
     val wc = val rc + 2 + n
     ==> word_add (word_add rc (word 2)) (word n) = wc`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_VAL] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_VAL] THEN
  CONV_TAC WORD_RULE);;

(* The success condition of the statement for a vector of csize bytes that  *)
(* fill the data, as the comparison of s2n_constant_time_equals decides it. *)

let S2N_CLIENT_COOKIE_RECV_OK = prove
 (`!(l:byte list) (cv:byte list) (cdata:int64) (csize:int32) n.
     LENGTH cv = val csize /\ n = val csize /\ LENGTH l = 2 + n /\
     n < 65536
     ==> (((LENGTH l = 2 + n /\ SUB_LIST(2,LENGTH l - 2) l = cv) /\
           (~(cdata = word 0) \/ csize = word 0)) <=>
          (word n:int32 = word 0 \/
           ~(cdata = word 0) /\ SUB_LIST(2,n) l = cv))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `(2 + n) - 2 = n`; WORD_VAL] THEN
  ASM_CASES_TAC `csize:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `LENGTH(cv:byte list) = val(csize:int32)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LENGTH_EQ_NIL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES];
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The tests of conn, of the unit tests and of the extension and *)
(* the fewer than 2 bytes are paths of S2N_RUN_TAC; then, with the decoder   *)
(* unwound for n (cookie_ok the success condition), the cases n not csize, *)
(* the data shorter than the vector, longer, and the comparison by           *)
(* s2n_constant_time_equals, true or false. The postcondition is reduced in *)
(* each case first, and the equations that the simulation would rewrite      *)
(* with are then dropped from the assumptions.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_COOKIE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_COOKIE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_COOKIE_RECV_GCC13_O2_EXEC in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and ut_tac = sim S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ru = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rr = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ct = sim S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let ru_args =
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
  and ct_args =
   [`word_add bdata (word(val(word_add rc (word 2):int32))):int64`;
    `cdata:int64`; `word n:int32`; `SUB_LIST(2,n) (l:byte list)`;
    `cv:byte list`; `pc:num`; `read X30 s`] in
  let cur_state (asl,w) = rand w in
  let zx16 = MP_TAC(SPEC `n:num` S2N_CLIENT_COOKIE_RECV_ZX16) THEN
             ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  (* The length n read, as a word, right after s2n_stuffer_read_uint16   *)
  let len_tac =
    W(fun (asl,w) ->
      let s = cur_state (asl,w) in
      SUBGOAL_THEN (subst [s,`s:armstate`]
        `word_bytereverse(read (memory :> bytes16
           (word_add bdata (word(val(rc:int32))))) s):int16 = word n`)
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
        EXPAND_TAC "n" THEN
        MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
          `val(wc:int32) - val(rc:int32)`; `l:byte list`; `0`; s]
          S2N_CLIENT_COOKIE_RECV_BYTES16) THEN
        ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MAP_EVERY UNDISCH_TAC
         [`~(val(wc:int32) < val(rc:int32) + 2)`;
          `val(rc:int32) <= val(wc:int32)`] THEN
        ARITH_TAC;
        ALL_TAC])
  (* The zero extensions of n after its loads (not val(word n) = n, which  *)
  (* would change the case facts)                                         *)
  and zx_tac =
    zx16 THEN
    DISCH_THEN(fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE(butlast(CONJUNCTS th) @
                                  [WORD_ZX_ZX_32_64])))
  (* The 32-bit argument n of the callees                                 *)
  and wreg_tac r =
    W(fun (asl,w) ->
      let s = cur_state (asl,w) in
      SUBGOAL_THEN (subst [s,`s:armstate`; r,`W1:(armstate,int32)component`]
                     `read W1 s = word n`)
      ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[] THEN zx16 THEN SIMP_TAC[];
        ALL_TAC])
  (* The bytes that s2n_constant_time_equals compares                     *)
  and ct_facts_tac =
    W(fun (asl,w) ->
      let s = cur_state (asl,w) in
      SUBGOAL_THEN (subst [s,`s:armstate`]
        `read (memory :> bytelist(word_add bdata
            (word(val(word_add rc (word 2):int32))),val(word n:int32))) s =
         SUB_LIST(2,n) l /\
         read (memory :> bytelist(cdata,val(word n:int32))) s = cv`)
      STRIP_ASSUME_TAC THENL
       [zx16 THEN DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
        MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `val(word_add rc (word 2):int32) = val rc + 2`
        ASSUME_TAC THENL
         [MATCH_MP_TAC S2N_CLIENT_COOKIE_RECV_VAL_ADD THEN S2N_VAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `n = val(csize:int32)` ASSUME_TAC THENL
         [MP_TAC(SPECL [`n:num`; `csize:int32`]
            S2N_CLIENT_COOKIE_RECV_NE) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [REWRITE_TAC[ASSUME `val(word_add rc (word 2):int32) = val rc + 2`]
          THEN
          REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(val rc + 2)) =
                       word_add (word_add bdata (word(val rc))) (word 2)`]
          THEN MATCH_MP_TAC S2N_CLIENT_COOKIE_RECV_BYTELIST_SUB THEN
          EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
            `~(val(wc:int32) <
               val(word_add rc (word 2):int32) + val(word n:int32))`)) THEN
          zx16 THEN DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC;
          FIRST_X_ASSUM(fun th ->
            if concl th = `n = val(csize:int32)` then REWRITE_TAC[th]
            else failwith "") THEN
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC]) in
  let base_subs =
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_in_unit_test",
    (fun k -> ut_tac [`ut:byte`; `pc:num`; `read X30 s`] k)] in
  let run0 = S2N_RUN_TAC (ex, base_subs @
   [layout "s2n_stuffer_read_uint16", (fun k -> ru ru_args k)]) in
  let run1 = S2N_RUN_TAC (ex, base_subs @
   [layout "s2n_stuffer_read_uint16", (fun k -> ru ru_args k THEN len_tac);
    layout "s2n_stuffer_raw_read",
    (fun k -> wreg_tac `W1` THEN rr rr_args k);
    layout "s2n_constant_time_equals",
    (fun k -> wreg_tac `W2` THEN ct_facts_tac THEN ct ct_args k)]) in
  let preserved =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let forget t =
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = t)) in
  let bit0 = S2N_PC_TAC[S2N_CLIENT_COOKIE_RECV_BIT0] in
  let start = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  (* The paths with the length n read, up to the comparison with the bytes *)
  (* left (B.CC), or to the end in the case of n not csize                 *)
  let sim_n =
    start THEN run1 THEN bit0 THEN run1 THEN zx_tac THEN S2N_PC_TAC[] THEN
    run1 in
  let sim_cc =
    sim_n THEN zx16 THEN
    DISCH_THEN(fun th ->
      S2N_PC_TAC([NOCARRY_WORD_SUB; WORD_ZX_ZX_32_64] @
                 butlast(CONJUNCTS th))) THEN
    run1 THEN TRY(S2N_PC_TAC[VAL_EQ_0] THEN run1) THEN
    TRY(S2N_PC_TAC[VAL_EQ_0] THEN run1) in
  let arith_facts =
    SUBGOAL_THEN `val(word_add rc (word 2):int32) = val rc + 2 /\
                  val(word_sub wc (word_add rc (word 2)):int32) =
                  val wc - (val rc + 2) /\
                  val(word n:int32) = n` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_CLIENT_COOKIE_RECV_VAL_ADD THEN S2N_VAL_ARITH_TAC;
        MATCH_MP_TAC S2N_CLIENT_COOKIE_RECV_AVAIL THEN S2N_VAL_ARITH_TAC;
        zx16 THEN SIMP_TAC[]];
      ALL_TAC] in
  let forget_arith =
    forget `n = val(csize:int32)` THEN
    forget `val(word_add rc (word 2):int32) = val rc + 2` THEN
    forget `val(word_sub wc (word_add rc (word 2)):int32) =
            val wc - (val rc + 2)` THEN
    forget `val(word n:int32) = n` in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `ut:byte`;
    `cdata:int64`; `csize:int32`; `cv:byte list`; `bdata:int64`;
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
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    ASM_CASES_TAC `extension:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN preserved THEN start THEN run0 THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (ut:byte)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* Not in the unit tests *)
    ASM_CASES_TAC `extension:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN vals THEN preserved THEN start THEN run0 THEN bit0 THEN
    run0 THEN S2N_FINAL_TAC] THEN
  ASM_CASES_TAC `extension:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL extension: the error of s2n_stuffer_read_uint16 *)
    STRIP_TAC THEN vals THEN preserved THEN
    MP_TAC(SPEC `stackpointer:int64` S2N_CLIENT_COOKIE_RECV_BUF_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    start THEN run0 THEN bit0 THEN run0 THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN vals THEN preserved THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_IMP_LE o check (fun th ->
    concl th = `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`)) THEN
  S2N_CLIENT_COOKIE_RECV_PURE_TAC
   `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_CLIENT_COOKIE_RECV_BYTELIST_LENGTH)) THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_CLIENT_COOKIE_RECV_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN ASM_REWRITE_TAC[] THENL
   [(* Fewer than 2 bytes: the error of s2n_stuffer_read_uint16 *)
    SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 2 /\
                  val(wc:int32) - val(rc:int32) < 2` STRIP_ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    start THEN run0 THEN bit0 THEN run0 THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The length n of the vector, the decoder for it, and cookie_ok *)
  ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
  SUBGOAL_THEN `n < 65536` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_SIMP_TAC[ARITH_RULE
     `~(l < 2) ==> MIN 2 (l - 0) = 2`] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:byte list`; `cv:byte list`]
    S2N_CLIENT_COOKIE_RECV_DECODE) THEN
  ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 2) /\
                ~(val(wc:int32) - val(rc:int32) < 2)` STRIP_ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `cookie_ok <=>
    (LENGTH(l:byte list) = 2 + tls_num (SUB_LIST (0,2) l) /\
     SUB_LIST (2,LENGTH l - 2) l = (cv:byte list)) /\
    (~(cdata:int64 = word 0) \/ csize:int32 = word 0)` THEN
  S2N_CLIENT_COOKIE_RECV_PURE_TAC `LENGTH(cv:byte list) = val(csize:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_CLIENT_COOKIE_RECV_BYTELIST_LENGTH)) THEN
  ASM_CASES_TAC `n = val(csize:int32)` THENL
   [ALL_TAC;
    (* n is not the size of the cookie *)
    SUBGOAL_THEN `~(val(word_sub (word n:int32) csize) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_CLIENT_COOKIE_RECV_NE]; ALL_TAC] THEN
    SUBGOAL_THEN `~cookie_ok` ASSUME_TAC THENL
     [EXPAND_TAC "cookie_ok" THEN STRIP_TAC THEN
      UNDISCH_TAC `LENGTH(cv:byte list) = val(csize:int32)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `cv:byte list`)) THEN
      REWRITE_TAC[LENGTH_SUB_LIST] THEN
      UNDISCH_TAC `~(n = val(csize:int32))` THEN
      UNDISCH_TAC `tls_num(SUB_LIST(0,2) (l:byte list)) = n` THEN
      UNDISCH_TAC `LENGTH(l:byte list) = 2 + tls_num(SUB_LIST(0,2) l)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN sim_n THEN S2N_FINAL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word n:int32) csize) = 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_CLIENT_COOKIE_RECV_NE]; ALL_TAC] THEN
  arith_facts THEN
  SUBGOAL_THEN `val(word_add rc (word 2):int32) <= val(wc:int32)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 2 + n` THENL
   [(* Fewer bytes left than n: s2n_stuffer_raw_read fails *)
    SUBGOAL_THEN `~cookie_ok` ASSUME_TAC THENL
     [EXPAND_TAC "cookie_ok" THEN
      MATCH_MP_TAC(TAUT `~a ==> ~((a /\ b) /\ c)`) THEN
      UNDISCH_TAC `tls_num(SUB_LIST(0,2) (l:byte list)) = n` THEN
      UNDISCH_TAC `val(wc:int32) - val(rc:int32) < 2 + n` THEN
      UNDISCH_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(wc:int32) - val(rc:int32) < 2 + val(csize:int32)`
     (fun th -> REWRITE_TAC[th]) THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `val(word_sub wc (word_add rc (word 2)):int32) <= val(word n:int32) /\
      val(wc:int32) < val(word_add rc (word 2):int32) + val(word n:int32)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC]
    THEN forget_arith THEN sim_cc THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `2 + n < val(wc:int32) - val(rc:int32)` THENL
   [(* More bytes left than n *)
    SUBGOAL_THEN `~cookie_ok` ASSUME_TAC THENL
     [EXPAND_TAC "cookie_ok" THEN
      MATCH_MP_TAC(TAUT `~a ==> ~((a /\ b) /\ c)`) THEN
      UNDISCH_TAC `tls_num(SUB_LIST(0,2) (l:byte list)) = n` THEN
      UNDISCH_TAC `2 + n < val(wc:int32) - val(rc:int32)` THEN
      UNDISCH_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(val(wc:int32) - val(rc:int32) < 2 + val(csize:int32))`
     (fun th -> REWRITE_TAC[th]) THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(val(word_sub wc (word_add rc (word 2)):int32) <= val(word n:int32))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    forget_arith THEN sim_cc THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The bytes left are the n bytes of the vector *)
  SUBGOAL_THEN `val(wc:int32) - val(rc:int32) = 2 + n` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_sub wc (word_add rc (word 2)):int32) <= val(word n:int32) /\
    ~(val(wc:int32) < val(word_add rc (word 2):int32) + val(word n:int32)) /\
    ~(word_add bdata (word(val(word_add rc (word 2):int32))):int64 =
      word 0) /\
    ~(val(wc:int32) - val(rc:int32) < 2 + val(csize:int32))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; S2N_VAL_ARITH_TAC] THEN
    MATCH_MP_TAC S2N_CLIENT_COOKIE_RECV_P_NONZERO THEN
    EXISTS_TAC `bsize:int32` THEN ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cookie_ok <=> word n:int32 = word 0 \/
                  ~(cdata:int64 = word 0) /\
                  SUB_LIST(2,n) (l:byte list) = cv`
  ASSUME_TAC THENL
   [EXPAND_TAC "cookie_ok" THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `tls_num(SUB_LIST(0,2) (l:byte list)) = n`
      then REWRITE_TAC[th] else failwith "") THEN
    MATCH_MP_TAC S2N_CLIENT_COOKIE_RECV_OK THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_add rc (word 2)) (word n):int32 = wc`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CLIENT_COOKIE_RECV_CURSOR THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  forget `val(wc:int32) - val(rc:int32) = 2 + n` THEN
  ASM_CASES_TAC
   `word n:int32 = word 0 \/
    ~(cdata:int64 = word 0) /\ SUB_LIST(2,n) (l:byte list) = cv` THEN
  ASM_REWRITE_TAC[] THEN forget_arith THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_iff(concl th) && lhand(concl th) = `cookie_ok:bool`)) THEN
  sim_cc THEN S2N_FINAL_TAC);;
