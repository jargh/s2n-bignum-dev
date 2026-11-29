(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_increment_sequence_number_spec.ml, for each   *)
(* size k from 0 to 8 and each number t of 0xff bytes at the end (from 0 to  *)
(* k): the list of the bytes is split into its elements, with a fact for the *)
(* byte at each address; the loop is simulated, the branch on each byte read *)
(* again after its increment being resolved by its value (0 for the bytes    *)
(* 0xff, nonzero for the next one), up to the return or to the error report  *)
(* when all the k bytes were 0xff. The bytes at the end are then the list    *)
(* whose value in network order is that of the old ones plus 1, modulo       *)
(* 256^k, so they are the bytes of that number. A list whose length is not   *)
(* the size contradicts the precondition.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_increment_sequence_number_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_increment_sequence_number"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Byte lists in memory: a list of k bytes, the byte at each address of a    *)
(* byte list and a byte list from the bytes at its addresses, and the bytes  *)
(* of a number modulo 256^k.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_IS_LENGTH_LEMMA k =
  let bs = map (fun j -> mk_var("b"^string_of_int j,`:byte`)) (0--(k-1)) in
  let l = `l:byte list` in
  let goal = mk_forall(l, mk_imp(mk_eq(mk_comb(`LENGTH:byte list->num`,l),
                                       mk_small_numeral k),
                       list_mk_exists(bs, mk_eq(l, mk_list(bs,`:byte`))))) in
  let rec sucs j = if j = 0 then `0` else mk_comb(`SUC`,sucs(j - 1)) in
  prove(goal,
    REWRITE_TAC[ARITH_RULE(mk_eq(mk_small_numeral k,sucs k));
                LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN MESON_TAC[]);;

let S2N_IS_BYTELIST_EL = prove
 (`!k (a:int64) l s j.
     read (memory :> bytelist(a,k)) s = l /\ j < k
     ==> read (memory :> bytes8(word_add a (word j))) s = EL j l`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
  INDUCT_TAC THEN REWRITE_TAC[LT; bytelist_clauses] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[EL; HD; TL; WORD_ADD_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`word_add a (word 1):int64`;
    `read (bytelist (word_add (a:int64) (word 1),k)) (read memory s)`;
    `s:armstate`; `n:num`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[SUC_INJ; GSYM NOT_SUC] THEN
    ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD1] THEN
  REWRITE_TAC[ADD_SYM]);;

let S2N_IS_BYTELIST_EQ = prove
 (`!k (a:int64) l s.
     LENGTH l = k /\
     (!j. j < k
          ==> read (memory :> bytes8(word_add a (word j))) s = EL j l)
     ==> read (memory :> bytelist(a,k)) s = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIST_EQ] THEN
  MP_TAC(SPECL [`a:int64`; `read (memory :> bytelist(a:int64,k)) s`;
                `k:num`; `s:armstate`] READ_BYTELIST_EQ_BYTES) THEN
  REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL [`k:num`; `a:int64`; `read (memory :> bytelist(a:int64,k)) s`;
                `s:armstate`; `j:num`] S2N_IS_BYTELIST_EL) THEN
  ASM_REWRITE_TAC[]);;

let S2N_IS_TLS_UINT_MOD = prove
 (`!k x. tls_uint k (x MOD 256 EXP k) = tls_uint k x`,
  REWRITE_TAC[tls_uint; BYTELIST_OF_NUM_MOD]);;

(* ------------------------------------------------------------------------- *)
(* Bytes: zero extensions, a byte that is not 0xff and its increment.        *)
(* ------------------------------------------------------------------------- *)

let S2N_IS_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_IS_ZX_CONV =
  SIMP_CONV[S2N_IS_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_IS_VAL255 = prove
 (`!b:byte. ~(b = word 255) ==> val b < 255`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let S2N_IS_INC_VAL = prove
 (`!b:byte. val b < 255
            ==> val(word_zx(word_add (word_zx b:int32) (word 1)):byte) =
                val b + 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `val(b:byte) MOD 4294967296 = val b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(b:byte) + 1) MOD 4294967296 = val b + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_IS_VAL_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics: the facts of the bytes at s0, a branch resolved by the values,   *)
(* and the simulation up to the return.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_IS_BYTES_TAC k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "bytelist")) (concl th) then
      MAP_EVERY (fun j ->
        MP_TAC(SPECL [mk_small_numeral k; `data:int64`; rand(concl th);
                      `s0:armstate`; mk_small_numeral j]
                     S2N_IS_BYTELIST_EL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
        CONV_TAC(LAND_CONV(RAND_CONV EL_CONV)) THEN
        REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC) (0--(k-1))
    else NO_TAC);;

let S2N_IS_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC ths THEN
    DISCH_TAC);;

let S2N_IS_RUN_ALL_TAC ths =
  let ex = S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_EXEC in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
     (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k)]) in
  let pcread = `read PC:armstate->int64` in
  let rec loop n gl =
    if n = 0 then failwith "S2N_IS_RUN_ALL_TAC" else
    (run THEN
     W(fun (asl,w) ->
       let pct = mk_comb(pcread,rand w) in
       let pcv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl))) in
       if pcv = `returnaddress:int64` then ALL_TAC
       else RULE_ASSUM_TAC(CONV_RULE S2N_IS_ZX_CONV) THEN
            S2N_IS_PC_TAC ths THEN loop (n - 1))) gl in
  loop 30;;

(* ------------------------------------------------------------------------- *)
(* The path for the size k and t bytes 0xff at the end (already replaced by  *)
(* word 255 in the goal), with b(k-1-t) not 0xff if t < k.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_IS_PATH_TAC k t =
  let bs = map (fun j -> mk_var("b"^string_of_int j,`:byte`)) (0--(k-1)) in
  let ff = `word 255:byte` and zero = `word 0:byte` in
  let lold = mk_list(map (fun j -> if j >= k - t then ff else List.nth bs j)
                         (0--(k-1)),`:byte`) in
  let inc b = mk_comb(`\b:byte. word_zx(word_add (word_zx b:int32)
                                        (word 1)):byte`,b) in
  let lnew = mk_list(map (fun j -> if j > k - 1 - t then zero
                                   else if j = k - 1 - t
                                   then rand(concl(BETA_CONV
                                         (inc(List.nth bs j))))
                                   else List.nth bs j) (0--(k-1)),`:byte`) in
  let kt = mk_small_numeral k in
  let tnum l = mk_comb(`tls_num`,l) in
  let lhs1 = mk_binop `(+):num->num->num` (tnum lold) `1` in
  let pk = mk_binop `EXP` `256` kt in
  let bound_tac =
    REWRITE_TAC[tls_num; REVERSE; APPEND; num_of_bytelist; VAL_WORD;
                DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MAP_EVERY (fun b -> MP_TAC(ISPEC b VAL_BOUND)) bs THEN
    (if t < k then
       MP_TAC(MATCH_MP S2N_IS_VAL255
        (ASSUME(mk_neg(mk_eq(List.nth bs (k - 1 - t),ff)))))
     else ALL_TAC) THEN
    REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC in
  let incths =
    if t < k then
      [MATCH_MP S2N_IS_INC_VAL (MATCH_MP S2N_IS_VAL255
        (ASSUME(mk_neg(mk_eq(List.nth bs (k - 1 - t),ff)))))]
    else [] in
  (if t < k then
     SUBGOAL_THEN (mk_binop `(<):num->num->bool` lhs1 pk) ASSUME_TAC THENL
      [bound_tac; ALL_TAC] THEN
     FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM NOT_LE])
   else
     SUBGOAL_THEN (mk_binop `(<=):num->num->bool` pk lhs1) ASSUME_TAC THENL
      [bound_tac; ALL_TAC] THEN
     FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM NOT_LT])) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_IS_BYTES_TAC k THEN
  S2N_IS_RUN_ALL_TAC (S2N_IS_VAL_ZX8::ARITH_RULE `!x. ~(x + 1 = 0)`::incths)
  THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  (if k = 0 then ALL_TAC else
   (* The new bytes as the number plus 1 *)
   SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`tls_uint`,kt),lhs1),lnew))
    SUBST1_TAC THENL
    [ONCE_REWRITE_TAC[GSYM S2N_IS_TLS_UINT_MOD] THEN
     SUBGOAL_THEN (mk_eq(mk_binop `MOD` lhs1 pk,tnum lnew)) SUBST1_TAC THENL
      [(if t < k then
          MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ x = y ==> x MOD n = y`) THEN
          CONJ_TAC THENL [bound_tac; ALL_TAC]
        else ALL_TAC) THEN
       REWRITE_TAC[tls_num; REVERSE; APPEND; num_of_bytelist; VAL_WORD;
                   DIMINDEX_8] THEN
       REWRITE_TAC incths THEN CONV_TAC NUM_REDUCE_CONV THEN
       TRY ARITH_TAC;
       ALL_TAC] THEN
     SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:byte list->num`,lnew),kt))
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THENL
      [REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
     REWRITE_TAC[TLS_UINT_TLS_NUM];
     ALL_TAC] THEN
   MATCH_MP_TAC S2N_IS_BYTELIST_EQ THEN
   REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
   REWRITE_TAC[WORD_ADD_0] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
   RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV)) THEN
   ASM_REWRITE_TAC[]);;

(* The splits on the bytes from the end for the size k: the byte j is 0xff  *)
(* (replaced by word 255) or not                                            *)

let rec S2N_IS_TRAIL_TAC k j =
  if j < 0 then S2N_IS_PATH_TAC k k else
  let b = mk_var("b"^string_of_int j,`:byte`) in
  ASM_CASES_TAC (mk_eq(b,`word 255:byte`)) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN S2N_IS_TRAIL_TAC k (j - 1);
    S2N_IS_PATH_TAC k (k - 1 - j)];;

let S2N_IS_CASE_TAC k =
  SUBGOAL_THEN (mk_eq(`n:int32`,mk_comb(`word:num->int32`,mk_small_numeral k)))
   SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  let vth = WORD_REDUCE_CONV(mk_comb(`val:int32->num`,
              mk_comb(`word:num->int32`,mk_small_numeral k))) in
  RULE_ASSUM_TAC(REWRITE_RULE[vth]) THEN REWRITE_TAC[vth] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (S2N_IS_LENGTH_LEMMA k) o check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    rator(lhand(concl th)) = `LENGTH:byte list->num`)) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
  S2N_IS_TRAIL_TAC k (k - 1);;

let S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`blob:int64`; `data:int64`; `n:int32`;
    `l:byte list`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `LENGTH(l:byte list) = val(n:int32)` THENL
   [ALL_TAC;
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[ENSURES_TRIVIAL]]
  THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `n <= 8 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/
               n = 6 \/ n = 7 \/ n = 8`)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   (map S2N_IS_CASE_TAC (0--8)));;
