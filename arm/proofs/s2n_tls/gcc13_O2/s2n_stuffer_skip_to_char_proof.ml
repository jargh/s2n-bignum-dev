(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_skip_to_char_spec.ml: the error path  *)
(* of s2n_stuffer_validate for a NULL stuffer, the return when no byte is    *)
(* left, and the loop over the bytes, proved by the lemma S2N_STC_LOOP from  *)
(* its header (the label loop1) with k bytes before the read cursor already  *)
(* compared (none of them c, and the cursor at rc + k), by induction on the  *)
(* number of bytes left: the byte k is c (the cursor stays), or it is the    *)
(* last one (the cursor becomes wc), or the loop comes back with k + 1. The  *)
(* loop stores the read cursor, so the facts of the frame (the saved         *)
(* registers) and of the bytes are carried in its invariant.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_to_char_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_skip_to_char"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The index of the first c: when the byte k is the first c, and when there  *)
(* is none.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_STC_INDEX_FOUND = prove
 (`!l c k. k < LENGTH l /\ EL k l = c /\ (!j. j < k ==> ~(EL j l = c))
           ==> s2n_stc_index c l = k`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH] THEN MAP_EVERY X_GEN_TAC [`c:byte`; `k:num`] THEN
  STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
  REWRITE_TAC[EL; HD; TL; s2n_stc_index; LT_SUC; LT_0] THENL
   [SIMP_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `~(h:byte = c)` (fun th -> REWRITE_TAC[th; SUC_INJ]) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; EL; HD];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC j`) THEN
    ASM_REWRITE_TAC[LT_SUC; EL; TL]]);;

let S2N_STC_INDEX_NONE = prove
 (`!l c. (!j. j < LENGTH l ==> ~(EL j l = c))
         ==> s2n_stc_index c l = LENGTH l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; s2n_stc_index] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; EL; HD] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[SUC_INJ] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC j`) THEN
  ASM_REWRITE_TAC[LT_SUC; EL; TL]);;

(* ------------------------------------------------------------------------- *)
(* Bytes of a list in memory (as in s2n_constant_time_equals_proof.ml), zero *)
(* extensions, and the conditions of the branches.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_STC_BYTELIST_EL = prove
 (`!i (a:int64) n l s.
     read (memory :> bytelist(a,n)) s = l /\ i < n
     ==> read (memory :> bytes8(word_add a (word i))) s = EL i l`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[LT_SUC; LT_0; LT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT] THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EL; HD; WORD_ADD_0];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
    REWRITE_TAC[EL; TL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`word_add a (word 1):int64`; `n':num`;
      `read (bytelist (word_add a (word 1),n')) (read memory s)`;
      `s:armstate`]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD1] THEN
    REWRITE_TAC[ADD_SYM]]);;

let S2N_STC_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_STC_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_STC_ZX_WORD = prove
 (`!n. word_zx(word n:int64):int32 = word n`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The address of the byte at the index w2 (ldrb w3, [x1, w2, uxtw])         *)

let S2N_STC_ZX3 = prove
 (`!n. n < 2 EXP 32
       ==> word_zx(word_zx(word_zx(word n:int64):int32):int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 32` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; MOD_MOD_REFL] THEN
  SUBGOAL_THEN `n < 2 EXP 64` (fun th -> SIMP_TAC[MOD_LT; th]) THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 32` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The index after add w2, w2, #1                                           *)

let S2N_STC_INC = prove
 (`!n. n + 1 < 2 EXP 32
       ==> word_zx(word_add (word_zx (word n:int64):int32) (word 1)):int64 =
           word(n + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_STC_ZX_WORD; GSYM WORD_ADD] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `(n + 1) MOD 2 EXP 32 = n + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n + 1 < 2 EXP 32` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* The comparison of the byte with c (cmp w3, w20)                          *)

let S2N_STC_CMP = prove
 (`!x y:byte.
     val(word_sub (word_zx(word_zx(word_zx x:int32):int64):int32)
                  (word_zx(word_zx(word_zx y:int32):int64):int32)) = 0 <=>
     x = y`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SIMP_TAC[S2N_STC_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]);;

(* The comparison of the next index with the write cursor (cmp w4, w2)      *)

let S2N_STC_CMP2 = prove
 (`!(wc:int32) n.
     n < 2 EXP 32
     ==> (val(word_sub (word_zx(word_zx wc:int64):int32)
                       (word_zx(word n:int64):int32)) = 0 <=>
          n = val wc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_STC_ZX_WORD] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT] THEN MESON_TAC[]);;

(* The byte argument after "and w20, w1, #0xff"                              *)

let S2N_STC_AND = prove
 (`!x1:int64.
     word_zx(word_and (word_zx x1:int32) (word 255)):int64 =
     word_zx(word_zx(word_subword (word_subword (word_zx x1:int32) (0,16)
                                    :int16) (0,8):byte):int32)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* NONOVERLAPPING_TAC without the facts about the bytes that do not mention *)
(* the stuffer (it fails on the goals about the read cursor with them)       *)

let S2N_STC_NONOVERLAPPING_TAC (asl,w) =
  let drop th =
    let c = concl th in
    can (find_term ((=) `data:int64`)) c &&
    not (can (find_term ((=) `stuffer:int64`)) c) in
  NONOVERLAPPING_TAC (filter (fun (_,th) -> not (drop th)) asl,w);;

let S2N_STC_IS_ENSURES th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
      (concl th);;

(* ------------------------------------------------------------------------- *)
(* The loop, from its header with the index rc + k in w2 (k < wc - rc), the  *)
(* data pointer in x1, wc in x4, c in x20, the stuffer in x19 and the frame  *)
(* at sp (the saved x29, x30, x19 and x20), to the return.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_STC_LOOP_STMT =
 `!pc stuffer c data rc wc l sp returnaddress x29v x19v x20v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\ val rc <= val wc /\ val data + val wc <= 2 EXP 64 /\
     LENGTH l = val wc - val rc /\
     ALL (nonoverlapping (word_add stuffer (word 24),4))
      [word pc,libs2n_size; sp,32;
       word_add data (word(val rc)),val wc - val rc]
     ==> !n k. k < val(wc:int32) - val(rc:int32) /\
               val wc - val rc <= k + n /\
               (!j. j < k ==> ~(EL j l = c:byte))
         ==> ensures arm
              (\s. aligned_bytes_loaded s (word pc)
                     s2n_tls_libs2n_gcc13_O2_mc /\
                   read PC s = word(pc + s2n_stuffer_skip_to_char_loop1) /\
                   read SP s = sp /\
                   read X0 s = word 0 /\
                   read X1 s = data /\
                   read X2 s = word(val rc + k) /\
                   read X4 s = word_zx wc /\
                   read X19 s = stuffer /\
                   read X20 s = word_zx(word_zx c:int32) /\
                   read (memory :> bytes32(word_add stuffer (word 24))) s =
                   word(val rc + k) /\
                   read (memory :> bytelist(word_add data (word(val rc)),
                                            val wc - val rc)) s = l /\
                   read (memory :> bytes64 sp) s = x29v /\
                   read (memory :> bytes64(word_add sp (word 8))) s =
                   returnaddress /\
                   read (memory :> bytes64(word_add sp (word 16))) s = x19v /\
                   read (memory :> bytes64(word_add sp (word 24))) s = x20v)
              (\s. read PC s = returnaddress /\
                   read SP s = word_add sp (word 32) /\
                   read X29 s = x29v /\ read X30 s = returnaddress /\
                   read X19 s = x19v /\ read X20 s = x20v /\
                   read X0 s = word 0 /\
                   read (memory :> bytes32(word_add stuffer (word 24))) s =
                   word(val rc + s2n_stc_index c l))
              (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
               MAYCHANGE [X19; X20; X29; X30; SP] ,,
               MAYCHANGE [memory :> bytes(word_add stuffer (word 24),4)])`;;

let S2N_STC_LOOP = prove
 (S2N_STC_LOOP_STMT,
  let ex = S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(val(rc:int32) + k) + 1 < 2 EXP 32 /\ val(rc:int32) + k < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `k < val(wc:int32) - val(rc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  (* The byte k, at the address that the load computes *)
  MP_TAC(SPECL [`k:num`; `word_add data (word(val(rc:int32))):int64`;
                `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                `s0:armstate`] S2N_STC_BYTELIST_EL) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add data
      (word_zx(word_zx(word_zx(word (val(rc:int32) + k):int64):int32)
                :int32):int64))) s0 = EL k (l:byte list)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[S2N_STC_ZX3]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_STC_INC
    (ASSUME `(val(rc:int32) + k) + 1 < 2 EXP 32`)]) THEN
  ARM_STEPS_TAC ex (3--4) THEN
  ASM_CASES_TAC `EL k (l:byte list) = c` THENL
   [(* The byte k is c: the cursor stays at rc + k *)
    S2N_PC_TAC[S2N_STC_CMP] THEN ARM_STEPS_TAC ex (5--7) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:byte list`; `c:byte`; `k:num`] S2N_STC_INDEX_FOUND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  S2N_PC_TAC[S2N_STC_CMP] THEN ARM_STEPS_TAC ex (5--7) THEN
  S2N_PC_TAC[MATCH_MP S2N_STC_CMP2
    (ASSUME `(val(rc:int32) + k) + 1 < 2 EXP 32`)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_STC_ZX_WORD; GSYM ADD_ASSOC]) THEN
  ASM_CASES_TAC `val(rc:int32) + k + 1 = val(wc:int32)` THENL
   [(* The last byte: the cursor becomes wc *)
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (8--10) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:byte list`; `c:byte`] S2N_STC_INDEX_NONE) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `j:num = k` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`j < LENGTH(l:byte list)`; `~(j:num = k)`;
        `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
        `val(rc:int32) + k + 1 = val(wc:int32)`] THEN
      ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
        `val(rc:int32) + k + 1 = val(wc:int32)`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  (* Back at the header with k + 1: the induction hypothesis *)
  S2N_PC_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k + 1` o check (fun th ->
    is_forall(concl th) && S2N_STC_IS_ENSURES th)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`k < val(wc:int32) - val(rc:int32)`; `val(rc:int32) <= val(wc:int32)`;
        `~(val(rc:int32) + k + 1 = val(wc:int32))`] THEN ARITH_TAC;
      MAP_EVERY UNDISCH_TAC
       [`val(wc:int32) - val(rc:int32) <= k + SUC n`] THEN ARITH_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `j:num = k` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`j < k + 1`; `~(j:num = k)`] THEN ARITH_TAC];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC ex "s8" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_validate",
    (fun k -> S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
       S2N_STUFFER_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
      [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
       `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `c:byte`; `data:int64`; `rc:int32`;
    `wc:int32`; `l:byte list`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer: the error of s2n_stuffer_validate *)
    preserve THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN preserve THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The byte c as the low byte of x1, and the length of l *)
  SUBGOAL_THEN
   `word_subword (word_subword (word_zx(x1:int64):int32) (0,16):int16)
                 (0,8) = c:byte`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `W1`)) (concl th))) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                    READ_SUBWORD; DIMINDEX_16; DIMINDEX_8];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_STC_LENGTH o check (fun th ->
    is_eq(concl th) && rand(concl th) = `l:byte list`)) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  run THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
                              S2N_STC_AND]) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `c:byte`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) THEN
  ASM_CASES_TAC `wc:int32 = rc` THENL
   [(* No byte left: the cursor stays *)
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (12--14) THEN
    S2N_FINAL_TAC THEN
    SUBGOAL_THEN `l:byte list = []` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[SUB_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[s2n_stc_index; ADD_CLAUSES; WORD_VAL] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The loop, from the byte 0 *)
  S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (12--13) THEN
  MP_TAC(SPECL [`pc:num`; `stuffer:int64`; `c:byte`; `data:int64`;
    `rc:int32`; `wc:int32`; `l:byte list`;
    `word_sub stackpointer (word 32):int64`; `returnaddress:int64`;
    `x29_init:int64`; `x19_init:int64`; `x20_init:int64`] S2N_STC_LOOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [ALIGNED_WORD_TAC THEN NO_TAC; S2N_STC_NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`val(wc:int32) - val(rc:int32)`; `0`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LT] THEN
    SUBGOAL_THEN `~(val(wc:int32) = val(rc:int32))` MP_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
    UNDISCH_TAC `val(rc:int32) <= val(wc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ADD_CLAUSES;
              WORD_VAL] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV(fun t ->
    if t = `word_zx(rc:int32):int64` then REWRITE_CONV[word_zx] t
    else failwith "rc"))) THEN
  ARM_BIGSTEP_TAC ex "s14" THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE));;
