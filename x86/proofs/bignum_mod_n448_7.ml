(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Reduction modulo n_448, the order of the edwards448 basepoint.          *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/curve448/bignum_mod_n448_7.o";;
 ****)

let bignum_mod_n448_7_mc =
  define_assert_from_elf "bignum_mod_n448_7_mc" "x86/curve448/bignum_mod_n448_7.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x48; 0x8b; 0x4e; 0x30;  (* MOV (% rcx) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xc1; 0xe9; 0x3e;  (* SHR (% rcx) (Imm8 (word 62)) *)
  0x48; 0xb8; 0x0d; 0xbb; 0xa7; 0x54; 0x6d; 0x3d; 0x87; 0xdc;
                           (* MOV (% rax) (Imm64 (word 15890737349981092621)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x48; 0xb8; 0xaa; 0x70; 0x3a; 0x72; 0x8d; 0x3d; 0x93; 0xde;
                           (* MOV (% rax) (Imm64 (word 16038230375712583850)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd2;        (* MOV (% r10) (% rdx) *)
  0x48; 0xb8; 0x6f; 0xc9; 0x29; 0x51; 0xb6; 0x24; 0xb1; 0x3b;
                           (* MOV (% rax) (Imm64 (word 4301259484579875183)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd3;        (* MOV (% r11) (% rdx) *)
  0x48; 0xb8; 0x16; 0xdc; 0x35; 0x83; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 2201345046)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x48; 0x8b; 0x4e; 0x30;  (* MOV (% rcx) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xc1; 0xe1; 0x02;  (* SHL (% rcx) (Imm8 (word 2)) *)
  0x48; 0xc1; 0xe9; 0x02;  (* SHR (% rcx) (Imm8 (word 2)) *)
  0x4c; 0x03; 0x06;        (* ADD (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x13; 0x4e; 0x08;  (* ADC (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x13; 0x56; 0x10;  (* ADC (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x13; 0x5e; 0x18;  (* ADC (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x48; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rax) *)
  0x48; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rdx) *)
  0x48; 0x89; 0x4f; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rcx) *)
  0x48; 0xbe; 0x0d; 0xbb; 0xa7; 0x54; 0x6d; 0x3d; 0x87; 0xdc;
                           (* MOV (% rsi) (Imm64 (word 15890737349981092621)) *)
  0x49; 0x01; 0xf0;        (* ADD (% r8) (% rsi) *)
  0x48; 0xbe; 0xaa; 0x70; 0x3a; 0x72; 0x8d; 0x3d; 0x93; 0xde;
                           (* MOV (% rsi) (Imm64 (word 16038230375712583850)) *)
  0x49; 0x11; 0xf1;        (* ADC (% r9) (% rsi) *)
  0x48; 0xbe; 0x6f; 0xc9; 0x29; 0x51; 0xb6; 0x24; 0xb1; 0x3b;
                           (* MOV (% rsi) (Imm64 (word 4301259484579875183)) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x48; 0xbe; 0x16; 0xdc; 0x35; 0x83; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Imm64 (word 2201345046)) *)
  0x49; 0x11; 0xf3;        (* ADC (% r11) (% rsi) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0xbe; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xc0;
                           (* MOV (% rsi) (Imm64 (word 13835058055282163712)) *)
  0x48; 0x11; 0xf1;        (* ADC (% rcx) (% rsi) *)
  0x4c; 0x0f; 0x43; 0x07;  (* CMOVAE (% r8) (Memop Quadword (%% (rdi,0))) *)
  0x4c; 0x0f; 0x43; 0x4f; 0x08;
                           (* CMOVAE (% r9) (Memop Quadword (%% (rdi,8))) *)
  0x4c; 0x0f; 0x43; 0x57; 0x10;
                           (* CMOVAE (% r10) (Memop Quadword (%% (rdi,16))) *)
  0x4c; 0x0f; 0x43; 0x5f; 0x18;
                           (* CMOVAE (% r11) (Memop Quadword (%% (rdi,24))) *)
  0x48; 0x0f; 0x43; 0x47; 0x20;
                           (* CMOVAE (% rax) (Memop Quadword (%% (rdi,32))) *)
  0x48; 0x0f; 0x43; 0x57; 0x28;
                           (* CMOVAE (% rdx) (Memop Quadword (%% (rdi,40))) *)
  0x48; 0x0f; 0x43; 0x4f; 0x30;
                           (* CMOVAE (% rcx) (Memop Quadword (%% (rdi,48))) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x48; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rax) *)
  0x48; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rdx) *)
  0x48; 0x89; 0x4f; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rcx) *)
  0xc3                     (* RET *)
];;

let bignum_mod_n448_7_tmc = define_trimmed "bignum_mod_n448_7_tmc" bignum_mod_n448_7_mc;;

let BIGNUM_MOD_N448_7_EXEC = X86_MK_CORE_EXEC_RULE bignum_mod_n448_7_tmc;;


(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let n_448 = new_definition `n_448 = 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779`;;

let BIGNUM_MOD_N448_7_CORRECT = time prove
 (`!z x n pc.
      nonoverlapping (word pc,0x12a) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) (BUTLAST bignum_mod_n448_7_tmc) /\
                read RIP s = word pc /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,7) s = n)
           (\s. read RIP s = word (pc + 0x129) /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 7)) s0` THEN

  (*** The quotient q = floor(x / 2^446) <= 3 and the product q * c ***)

  X86_ACCSTEPS_TAC BIGNUM_MOD_N448_7_EXEC [4;8;9;10;13;14;15;18;19] (1--19) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist[mullo_s4;sum_s9;sum_s14;sum_s19]):real =
    &(val(word_ushr (x_6:int64) 62)) *
    &13818066809895115352007386748515426880336692474882178609894547503885`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        filter (is_ratconst o rand o concl) o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Solve the product equation for its lowest digit ***)

  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a + b * (c + d * (e + f * (g + h * &0))):real = x
    ==> a = x - b * c - b * d * e - b * d * f * g`) o
   REWRITE_RULE[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] o
   check (is_eq o concl)) THEN

  (*** v = (x mod 2^446) + q * c = x - q * n_448 < 2 * n_448 ***)

  X86_ACCSTEPS_TAC BIGNUM_MOD_N448_7_EXEC [23;24;25;26;28;30;31] (20--31) THEN
  SUBGOAL_THEN
   `&(val(word_ushr (word_shl (x_6:int64) 2) 2)):real =
    &(val x_6) - &2 pow 62 * &(val(word_ushr x_6 62))`
  ASSUME_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
      [sum_s23;sum_s24;sum_s25;sum_s26;sum_s28;sum_s30;sum_s31]):real =
    &n - &(val(word_ushr (x_6:int64) 62)) * &n_448`
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&n:real = &(bignum_of_wordlist
       [x_0;x_1;x_2;x_3;x_4;x_5;word_ushr (word_shl x_6 2) 2]) +
       &2 pow 446 * &(val(word_ushr (x_6:int64) 62))`
    SUBST1_TAC THENL
     [EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `&(val(mullo_s4:int64)):real`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `&(val(mullo_s4:int64)):real`
      then ALL_TAC else NO_TAC)] THEN
  ABBREV_TAC
   `v = bignum_of_wordlist
         [sum_s23;sum_s24;sum_s25;sum_s26;sum_s28;sum_s30;sum_s31]` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `v < 2 * n_448` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&n:real = &(bignum_of_wordlist
       [x_0;x_1;x_2;x_3;x_4;x_5;word_ushr (word_shl x_6 2) 2]) +
       &2 pow 446 * &(val(word_ushr (x_6:int64) 62))`
    SUBST1_TAC THENL
     [EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_CLAUSES] THEN
  DISCH_TAC THEN

  (*** The carry of v + (2^448 - n_448) is exactly [n_448 <= v] ***)

  X86_ACCSTEPS_TAC BIGNUM_MOD_N448_7_EXEC [40;42;44;46;47;48;50] (32--50) THEN
  SUBGOAL_THEN `carry_s50 <=> n_448 <= v` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `n_448 <= v <=> 2 EXP 448 <= v + (2 EXP 448 - n_448)`
    SUBST1_TAC THENL [REWRITE_TAC[n_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "v" THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** The selection and the final mathematics ***)

  X86_STEPS_TAC BIGNUM_MOD_N448_7_EXEC (51--64) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s64" THEN

  UNDISCH_TAC `v + val (word_ushr (x_6:int64) 62) * n_448 = n` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD] THEN
  MP_TAC(SPECL [`v:num`; `n_448`] MOD_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_LT]) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  EXPAND_TAC "v" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[n_448] THEN REAL_ARITH_TAC);;

let BIGNUM_MOD_N448_7_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_mod_n448_7_tmc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_mod_n448_7_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_mod_n448_7_tmc BIGNUM_MOD_N448_7_CORRECT);;

let BIGNUM_MOD_N448_7_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_mod_n448_7_mc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_mod_n448_7_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MOD_N448_7_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_mod_n448_7_windows_mc = define_from_elf
   "bignum_mod_n448_7_windows_mc" "x86/curve448/bignum_mod_n448_7.obj";;

let bignum_mod_n448_7_windows_tmc = define_trimmed "bignum_mod_n448_7_windows_tmc" bignum_mod_n448_7_windows_mc;;

let BIGNUM_MOD_N448_7_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_mod_n448_7_windows_tmc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_mod_n448_7_windows_tmc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_mod_n448_7_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_mod_n448_7_windows_tmc bignum_mod_n448_7_tmc
    BIGNUM_MOD_N448_7_CORRECT);;

let BIGNUM_MOD_N448_7_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_mod_n448_7_windows_mc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_mod_n448_7_windows_mc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_mod_n448_7_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MOD_N448_7_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mod_n448_7" subroutine_signatures)
    BIGNUM_MOD_N448_7_CORRECT
    BIGNUM_MOD_N448_7_EXEC;;

let BIGNUM_MOD_N448_7_SAFE = time prove
 (`exists f_events.
       forall e z x pc.
           nonoverlapping (word pc,298) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) (BUTLAST bignum_mod_n448_7_tmc) /\
                    read RIP s = word pc /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 297) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MOD_N448_7_EXEC);;

let BIGNUM_MOD_N448_7_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_mod_n448_7_tmc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_mod_n448_7_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer returnaddress /\
                         memaccess_inbounds e2
                            [x,56; z,56; stackpointer,8]
                            [z,56; stackpointer,0]))
               (MAYCHANGE [RSP] ,,
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_mod_n448_7_tmc BIGNUM_MOD_N448_7_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MOD_N448_7_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_mod_n448_7_mc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_mod_n448_7_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer returnaddress /\
                         memaccess_inbounds e2
                            [x,56; z,56; stackpointer,8]
                            [z,56; stackpointer,0]))
               (MAYCHANGE [RSP] ,,
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MOD_N448_7_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MOD_N448_7_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_mod_n448_7_windows_tmc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_mod_n448_7_windows_tmc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_mod_n448_7_windows_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc (word_sub stackpointer (word 16))
                                       returnaddress /\
                         memaccess_inbounds e2
                            [x,56; z,56; word_sub stackpointer (word 16),24]
                            [z,56; word_sub stackpointer (word 16),16]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum(z,7);
                           memory :> bytes(word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_mod_n448_7_windows_tmc bignum_mod_n448_7_tmc
    BIGNUM_MOD_N448_7_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MOD_N448_7_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_mod_n448_7_windows_mc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_mod_n448_7_windows_mc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_mod_n448_7_windows_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc (word_sub stackpointer (word 16))
                                       returnaddress /\
                         memaccess_inbounds e2
                            [x,56; z,56; word_sub stackpointer (word 16),24]
                            [z,56; word_sub stackpointer (word 16),16]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum(z,7);
                           memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MOD_N448_7_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
