(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiplication modulo p_448 of a single word and a 7-word bignum.         *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/curve448/bignum_cmul_p448_alt.o";;
 ****)

let bignum_cmul_p448_alt_mc = define_assert_from_elf "bignum_cmul_p448_alt_mc" "x86/curve448/bignum_cmul_p448_alt.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x01;        (* MOV (% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% rsi) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x48; 0x8b; 0x41; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% rsi) *)
  0x4d; 0x31; 0xd2;        (* XOR (% r10) (% r10) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x48; 0x8b; 0x41; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% rsi) *)
  0x4d; 0x31; 0xdb;        (* XOR (% r11) (% r11) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x48; 0x8b; 0x41; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% rsi) *)
  0x48; 0x31; 0xdb;        (* XOR (% rbx) (% rbx) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x41; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% rsi) *)
  0x48; 0x31; 0xed;        (* XOR (% rbp) (% rbp) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x41; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rcx,40))) *)
  0x48; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% rsi) *)
  0x4d; 0x31; 0xe4;        (* XOR (% r12) (% r12) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x8b; 0x41; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rcx,48))) *)
  0x48; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% rsi) *)
  0x48; 0x31; 0xc9;        (* XOR (% rcx) (% rcx) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8d; 0x41; 0x01;  (* LEA (% rax) (%% (rcx,1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x48; 0xc1; 0xe9; 0x20;  (* SHR (% rcx) (Imm8 (word 32)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x48; 0x11; 0xcb;        (* ADC (% rbx) (% rcx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967296)) *)
  0xba; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 0)) *)
  0xf5;                    (* CMC *)
  0x48; 0x0f; 0x43; 0xc2;  (* CMOVAE (% rax) (% rdx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x48; 0x89; 0x5f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rbp) *)
  0x4c; 0x89; 0x67; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r12) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let bignum_cmul_p448_alt_tmc = define_trimmed "bignum_cmul_p448_alt_tmc" bignum_cmul_p448_alt_mc;;

let BIGNUM_CMUL_P448_ALT_EXEC = X86_MK_CORE_EXEC_RULE bignum_cmul_p448_alt_tmc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let VAL_WORD_SHL_USHR_32 = prove
 (`!x:int64.
        &(val(word_shl x 32)):real =
        &2 pow 32 * &(val x) - &2 pow 64 * &(val(word_ushr x 32))`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`; MOD_MULT2] THEN
  MP_TAC(SPECL [`val(x:int64)`; `2 EXP 32`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let BIGNUM_CMUL_P448_ALT_CORRECT = time prove
 (`!z c x a pc.
        nonoverlapping (word pc,0xed) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST bignum_cmul_p448_alt_tmc) /\
                  read RIP s = word(pc + 0x4) /\
                  C_ARGUMENTS [z; c; x] s /\
                  bignum_from_memory (x,7) s = a)
             (\s. read RIP s = word (pc + 0xe8) /\
                  bignum_from_memory (z,7) s = (val c * a) MOD p_448)
             (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11;
                         RBX; RBP; R12] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `c:int64`; `x:int64`; `a:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_" `bignum_from_memory (x,7) s0` THEN

  (*** The initial multiply c * a = l + 2^448 * h ***)

  X86_ACCSTEPS_TAC BIGNUM_CMUL_P448_ALT_EXEC (1--35) (1--40) THEN
  ABBREV_TAC
   `l = bignum_of_wordlist
         [mullo_s3; sum_s9; sum_s14; sum_s19; sum_s24; sum_s29; sum_s34]` THEN
  SUBGOAL_THEN `l + 2 EXP 448 * val(sum_s35:int64) = val(c:int64) * a`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l"; "a"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  SUBGOAL_THEN `l < 2 EXP 448 /\ val(sum_s35:int64) + 1 < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "l" THEN MATCH_MP_TAC(ARITH_RULE
       `n < 2 EXP (64 * 7) ==> n < 2 EXP 448`) THEN
      MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
      REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN `a < 2 EXP 448` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN MP_TAC(SPEC `x_6:int64` VAL_BOUND_64) THEN
      MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
       [`x_0:int64`; `x_1:int64`; `x_2:int64`; `x_3:int64`;
        `x_4:int64`; `x_5:int64`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(c:int64) * a <= (2 EXP 64 - 1) * (2 EXP 448 - 1)`
    MP_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN MP_TAC(SPEC `c:int64` VAL_BOUND_64) THEN
      UNDISCH_TAC `a < 2 EXP 448` THEN ARITH_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (can (term_match [] `l + 2 EXP 448 * h = n`) o concl)) THEN
      ARITH_TAC];
    ALL_TAC] THEN

  (*** The fold, adding (2^224 + 1) * (h + 1) to l ***)

  X86_ACCSTEPS_TAC BIGNUM_CMUL_P448_ALT_EXEC [41;42;43;44;45;46;47] (41--47) THEN
  SUBGOAL_THEN
   `2 EXP 448 <=
    l + val(word_add (sum_s35:int64) (word 1)) +
    2 EXP 192 * val(word_shl (word_add (sum_s35:int64) (word 1)) 32) +
    2 EXP 256 * val(word_ushr (word_add (sum_s35:int64) (word 1)) 32) <=>
    carry_s47`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "l" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add (sum_s35:int64) (word 1)) = val(sum_s35:int64) + 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p_448 <= l + val(sum_s35:int64) * (2 EXP 224 + 1) <=> carry_s47`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    REWRITE_TAC[VAL_WORD_SHL_USHR_32] THEN
    REWRITE_TAC[ASSUME
     `val(word_add (sum_s35:int64) (word 1)) = val(sum_s35:int64) + 1`] THEN
    REWRITE_TAC[p_448; GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The final optional subtraction of 2^224 + 1 ***)

  X86_ACCSTEPS_TAC BIGNUM_CMUL_P448_ALT_EXEC [52;53;54;55;56;57;58] (48--65) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s65" THEN

  SUBGOAL_THEN
   `(val(c:int64) * a) MOD p_448 =
    (l + val(sum_s35:int64) * (2 EXP 224 + 1)) MOD p_448`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [SYM(check (can (term_match [] `l + 2 EXP 448 * h = n`) o concl) th)]) THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(a == b) (mod p) ==> (l + a * h == l + h * b) (mod p)`) THEN
    REWRITE_TAC[CONG; p_448] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`64 * 7`;
    `if p_448 <= l + val(sum_s35:int64) * (2 EXP 224 + 1)
     then &(l + val(sum_s35:int64) * (2 EXP 224 + 1)) - &p_448
     else &(l + val(sum_s35:int64) * (2 EXP 224 + 1)):real`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC;
    MP_TAC(SPECL [`l + val(sum_s35:int64) * (2 EXP 224 + 1)`; `p_448`]
      MOD_CASES) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`l < 2 EXP 448`; `val(sum_s35:int64) + 1 < 2 EXP 64`] THEN
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[VAL_WORD_SHL_USHR_32] THEN
  REWRITE_TAC[ASSUME
   `val(word_add (sum_s35:int64) (word 1)) = val(sum_s35:int64) + 1`] THEN
  REWRITE_TAC[ASSUME
   `p_448 <= l + val(sum_s35:int64) * (2 EXP 224 + 1) <=> carry_s47`] THEN
  BOOL_CASES_TAC `carry_s47:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  EXPAND_TAC "l" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_CMUL_P448_ALT_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z c x a pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 24),32) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 24),24))
            [(word pc,LENGTH bignum_cmul_p448_alt_tmc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_cmul_p448_alt_tmc) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_cmul_p448_alt_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; c; x] s /\
                  bignum_from_memory (x,7) s = a)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = (val c * a) MOD p_448)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 24),24)])`,
  X86_PROMOTE_RETURN_STACK_TAC bignum_cmul_p448_alt_tmc BIGNUM_CMUL_P448_ALT_CORRECT
    `[RBX; RBP; R12]` 24);;

let BIGNUM_CMUL_P448_ALT_SUBROUTINE_CORRECT = time prove
 (`!z c x a pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 24),32) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 24),24))
            [(word pc,LENGTH bignum_cmul_p448_alt_mc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_cmul_p448_alt_mc) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_cmul_p448_alt_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; c; x] s /\
                  bignum_from_memory (x,7) s = a)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = (val c * a) MOD p_448)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 24),24)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_CMUL_P448_ALT_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_cmul_p448_alt_windows_mc = define_from_elf
   "bignum_cmul_p448_alt_windows_mc" "x86/curve448/bignum_cmul_p448_alt.obj";;

let bignum_cmul_p448_alt_windows_tmc = define_trimmed "bignum_cmul_p448_alt_windows_tmc" bignum_cmul_p448_alt_windows_mc;;

let BIGNUM_CMUL_P448_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z c x a pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 40),48) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 40),40))
            [(word pc,LENGTH bignum_cmul_p448_alt_windows_tmc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_cmul_p448_alt_windows_tmc) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_cmul_p448_alt_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; c; x] s /\
                  bignum_from_memory (x,7) s = a)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = (val c * a) MOD p_448)
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 40),40)])`,
  WINDOWS_X86_WRAP_STACK_TAC bignum_cmul_p448_alt_windows_tmc bignum_cmul_p448_alt_tmc
    BIGNUM_CMUL_P448_ALT_CORRECT `[RBX; RBP; R12]` 24);;

let BIGNUM_CMUL_P448_ALT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z c x a pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 40),48) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 40),40))
            [(word pc,LENGTH bignum_cmul_p448_alt_windows_mc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_cmul_p448_alt_windows_mc) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_cmul_p448_alt_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; c; x] s /\
                  bignum_from_memory (x,7) s = a)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = (val c * a) MOD p_448)
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 40),40)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_CMUL_P448_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_cmul_p448_alt" subroutine_signatures)
    BIGNUM_CMUL_P448_ALT_CORRECT
    BIGNUM_CMUL_P448_ALT_EXEC;;

let BIGNUM_CMUL_P448_ALT_SAFE = time prove
 (`exists f_events.
       forall e z c x pc.
           nonoverlapping (word pc,237) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) (BUTLAST bignum_cmul_p448_alt_tmc) /\
                    read RIP s = word (pc + 4) /\
                    C_ARGUMENTS [z; c; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 232) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (MAYCHANGE
                [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11; RBX; RBP; R12] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_CMUL_P448_ALT_EXEC);;

let BIGNUM_CMUL_P448_ALT_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z c x pc stackpointer returnaddress.
           nonoverlapping (word_sub stackpointer (word 24),32) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 24),24))
               [word pc,LENGTH bignum_cmul_p448_alt_tmc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_cmul_p448_alt_tmc) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_cmul_p448_alt_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; c; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc (word_sub stackpointer (word 24))
                                       returnaddress /\
                         memaccess_inbounds e2
                            [x,56; z,56; word_sub stackpointer (word 24),32]
                            [z,56; word_sub stackpointer (word 24),24]))
               (MAYCHANGE [RSP] ,,
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum(z,7);
                           memory :> bytes(word_sub stackpointer (word 24),24)])`,
  X86_PROMOTE_RETURN_STACK_TAC bignum_cmul_p448_alt_tmc BIGNUM_CMUL_P448_ALT_SAFE
    `[RBX; RBP; R12]` 24 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_CMUL_P448_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z c x pc stackpointer returnaddress.
           nonoverlapping (word_sub stackpointer (word 24),32) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 24),24))
               [word pc,LENGTH bignum_cmul_p448_alt_mc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_cmul_p448_alt_mc) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_cmul_p448_alt_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; c; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc (word_sub stackpointer (word 24))
                                       returnaddress /\
                         memaccess_inbounds e2
                            [x,56; z,56; word_sub stackpointer (word 24),32]
                            [z,56; word_sub stackpointer (word 24),24]))
               (MAYCHANGE [RSP] ,,
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum(z,7);
                           memory :> bytes(word_sub stackpointer (word 24),24)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_CMUL_P448_ALT_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_CMUL_P448_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z c x pc stackpointer returnaddress.
           nonoverlapping (word_sub stackpointer (word 40),48) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 40),40))
               [word pc,LENGTH bignum_cmul_p448_alt_windows_tmc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_cmul_p448_alt_windows_tmc) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_cmul_p448_alt_windows_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; c; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc (word_sub stackpointer (word 40))
                                       returnaddress /\
                         memaccess_inbounds e2
                            [x,56; z,56; word_sub stackpointer (word 40),48]
                            [z,56; word_sub stackpointer (word 40),40]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum(z,7);
                           memory :> bytes(word_sub stackpointer (word 40),40)])`,
  WINDOWS_X86_WRAP_STACK_TAC bignum_cmul_p448_alt_windows_tmc bignum_cmul_p448_alt_tmc
    BIGNUM_CMUL_P448_ALT_SAFE `[RBX; RBP; R12]` 24 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_CMUL_P448_ALT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z c x pc stackpointer returnaddress.
           nonoverlapping (word_sub stackpointer (word 40),48) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 40),40))
               [word pc,LENGTH bignum_cmul_p448_alt_windows_mc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_cmul_p448_alt_windows_mc) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_cmul_p448_alt_windows_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; c; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc (word_sub stackpointer (word 40))
                                       returnaddress /\
                         memaccess_inbounds e2
                            [x,56; z,56; word_sub stackpointer (word 40),48]
                            [z,56; word_sub stackpointer (word 40),40]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum(z,7);
                           memory :> bytes(word_sub stackpointer (word 40),40)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_CMUL_P448_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
