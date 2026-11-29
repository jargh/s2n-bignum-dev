(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_sequence_number_to_uint64_spec.ml: the error  *)
(* report for a NULL blob, and for each size from 0 to 8 the loop unrolled:  *)
(* the list of the bytes is split into its elements, with a fact for the     *)
(* byte at each address, and the value that the code accumulates (each byte *)
(* shifted by LSL with a register) is that of the bytes in network order.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sequence_number_to_uint64_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_sequence_number_to_uint64"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* A list of k bytes, the byte at each address of a byte list in memory, a   *)
(* byte as a 64-bit word, and a number of the form b + 256 * y.              *)
(* ------------------------------------------------------------------------- *)

let S2N_SN_LENGTH_LEMMA k =
  let bs = map (fun j -> mk_var("b"^string_of_int j,`:byte`)) (0--(k-1)) in
  let l = `l:byte list` in
  let goal = mk_forall(l, mk_imp(mk_eq(mk_comb(`LENGTH:byte list->num`,l),
                                       mk_small_numeral k),
                       list_mk_exists(bs, mk_eq(l, mk_list(bs,`:byte`))))) in
  let rec sucs j = if j = 0 then `0` else mk_comb(`SUC`,sucs(j - 1)) in
  prove(goal,
    REWRITE_TAC[ARITH_RULE(mk_eq(mk_small_numeral k,sucs k));
                LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN MESON_TAC[]);;

let S2N_SN_BYTELIST_EL = prove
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

let S2N_SN_WORD_VAL = prove
 (`!b:byte. word(val b):int64 = word_zx b`,
  REWRITE_TAC[word_zx]);;

let S2N_SN_WORD_CONS = prove
 (`!(b:byte) y. word(val b + 256 * y):int64 =
                word_add (word_zx b) (word_shl (word y) 8)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[word_zx; WORD_SHL_WORD; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

(* For a size k at s0: l split into the bytes b0, ..., b(k-1), with the fact *)
(* of the byte at data + j for each j                                        *)

let S2N_SN_BYTES_TAC k =
  FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `l:byte list`)) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (S2N_SN_LENGTH_LEMMA k) o CONJUNCT1) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "bytelist")) (concl th) then
      MAP_EVERY (fun j ->
        MP_TAC(SPECL [mk_small_numeral k; `data:int64`; rand(concl th);
                      `s0:armstate`; mk_small_numeral j]
                     S2N_SN_BYTELIST_EL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
        CONV_TAC(LAND_CONV(RAND_CONV EL_CONV)) THEN
        REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC) (0--(k-1))
    else NO_TAC);;

(* A branch of the loop, on a condition that reduces to a constant           *)

let S2N_SN_PC_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    DISCH_TAC);;

(* The case of a size k: 10 steps to the loop, 9 for each byte, 2 for the   *)
(* return (for k = 0, 4 steps to the test of the size and 2 for the return), *)
(* and the value of the bytes                                                *)

let S2N_SN_CASE_TAC k =
  let ex = S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_EXEC in
  SUBGOAL_THEN (mk_eq(`n:int32`,mk_comb(`word:num->int32`,mk_small_numeral k)))
   SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV)) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_SN_BYTES_TAC k THEN
  ARM_STEPS_TAC ex (1--4) THEN S2N_SN_PC_TAC THEN
  (if k = 0 then ARM_STEPS_TAC ex (5--6) else
   ARM_STEPS_TAC ex (5--10) THEN
   MAP_EVERY (fun j ->
     ARM_STEPS_TAC ex ((10 + 9 * j + 1)--(10 + 9 * j + 9)) THEN
     S2N_SN_PC_TAC) (0--(k-1)) THEN
   ARM_STEPS_TAC ex ((10 + 9 * k + 1)--(10 + 9 * k + 2))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tls_num; REVERSE; APPEND; num_of_bytelist; S2N_SN_WORD_CONS;
              MULT_CLAUSES; ADD_CLAUSES; S2N_SN_WORD_VAL; word_jshl;
              DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  TRY(CONV_TAC WORD_BLAST);;

let S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`blob:int64`; `out:int64`; `data:int64`; `n:int32`;
    `l:byte list`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `blob:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL blob: the error report in a frame of 16 bytes *)
    STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
      (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k)])
    THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(blob:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `n <= 8 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/
               n = 6 \/ n = 7 \/ n = 8`)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   (map S2N_SN_CASE_TAC (0--8)));;
