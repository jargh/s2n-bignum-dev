(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Addition modulo p_448, the field characteristic for curve448.             *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/curve448/bignum_add_p448.o";;
 ****)

let bignum_add_p448_mc = define_assert_from_elf "bignum_add_p448_mc" "x86/curve448/bignum_add_p448.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x46; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rsi,24))) *)
  0x49; 0x01; 0xc8;        (* ADD (% r8) (% rcx) *)
  0x4c; 0x8b; 0x4e; 0x20;  (* MOV (% r9) (Memop Quadword (%% (rsi,32))) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x4c; 0x8b; 0x56; 0x28;  (* MOV (% r10) (Memop Quadword (%% (rsi,40))) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x4c; 0x8b; 0x5e; 0x30;  (* MOV (% r11) (Memop Quadword (%% (rsi,48))) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x8b; 0x76; 0x10;  (* MOV (% rsi) (Memop Quadword (%% (rsi,16))) *)
  0xf9;                    (* STCF *)
  0x48; 0x13; 0x02;        (* ADC (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x13; 0x4a; 0x08;  (* ADC (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x48; 0x13; 0x72; 0x10;  (* ADC (% rsi) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x13; 0x42; 0x18;  (* ADC (% r8) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x13; 0x4a; 0x20;  (* ADC (% r9) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x13; 0x52; 0x28;  (* ADC (% r10) (Memop Quadword (%% (rdx,40))) *)
  0x4c; 0x13; 0x5a; 0x30;  (* ADC (% r11) (Memop Quadword (%% (rdx,48))) *)
  0xf5;                    (* CMC *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x48; 0x83; 0xd8; 0x00;  (* SBB (% rax) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xde; 0x00;  (* SBB (% rsi) (Imm8 (word 0)) *)
  0x49; 0x19; 0xd0;        (* SBB (% r8) (% rdx) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x48; 0x89; 0x77; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rsi) *)
  0x4c; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r9) *)
  0x4c; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r11) *)
  0xc3                     (* RET *)
];;

let bignum_add_p448_tmc = define_trimmed "bignum_add_p448_tmc" bignum_add_p448_mc;;

let BIGNUM_ADD_P448_EXEC = X86_MK_CORE_EXEC_RULE bignum_add_p448_tmc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let BIGNUM_ADD_P448_CORRECT = time prove
 (`!z x y m n pc.
        nonoverlapping (word pc,0x92) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST bignum_add_p448_tmc) /\
                  read RIP s = word pc /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = m /\
                  bignum_from_memory (y,7) s = n)
             (\s. read RIP s = word (pc + 0x91) /\
                  (m < p_448 /\ n < p_448
                   ==> bignum_from_memory (z,7) s = (m + n) MOD p_448))
          (MAYCHANGE [RIP; RSI; RDX; RAX; RCX; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the m < p_448 /\ n < p_448 assumption ***)

  ASM_CASES_TAC `m < p_448 /\ n < p_448` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC BIGNUM_ADD_P448_EXEC (1--38)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes (x,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (y,8 * 7)) s0` THEN

  (*** The initial addition of 2^224 to x, which does not overflow ***)

  X86_ACCSTEPS_TAC BIGNUM_ADD_P448_EXEC [3;5;7;9] (1--9) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[m_0;m_1;m_2;sum_s3;sum_s5;sum_s7;sum_s9] = m + 2 EXP 224`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
      UNDISCH_TAC `m < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    EXPAND_TAC "m" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** The main addition of y + 1, with carry <=> x + y >= p_448 ***)

  X86_ACCSTEPS_TAC BIGNUM_ADD_P448_EXEC [14;15;16;17;18;19;20] (10--20) THEN
  SUBGOAL_THEN `carry_s20 <=> p_448 <= m + n` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN
     `p_448 <= m + n <=>
      2 EXP 448 <=
      bignum_of_wordlist[m_0;m_1;m_2;sum_s3;sum_s5;sum_s7;sum_s9] + n + 1`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** The final optional subtraction of 2^224 + 1 ***)

  X86_ACCSTEPS_TAC BIGNUM_ADD_P448_EXEC [25;26;27;28;29;30;31] (21--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s38" THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`64 * 7`;
    `if p_448 <= m + n then &(m + n) - &p_448 else &(m + n):real`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_ADD_CASES; GSYM NOT_LE; COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB]] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_CASES_TAC `p_448 <= m + n` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; GSYM NOT_LE] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_ADD_P448_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_add_p448_tmc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_add_p448_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = m /\
                  bignum_from_memory (y,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (m < p_448 /\ n < p_448
                   ==> bignum_from_memory (z,7) s = (m + n) MOD p_448))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_add_p448_tmc BIGNUM_ADD_P448_CORRECT);;

let BIGNUM_ADD_P448_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_add_p448_mc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_add_p448_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = m /\
                  bignum_from_memory (y,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (m < p_448 /\ n < p_448
                   ==> bignum_from_memory (z,7) s = (m + n) MOD p_448))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_ADD_P448_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_add_p448_windows_mc = define_from_elf
   "bignum_add_p448_windows_mc" "x86/curve448/bignum_add_p448.obj";;

let bignum_add_p448_windows_tmc = define_trimmed "bignum_add_p448_windows_tmc" bignum_add_p448_windows_mc;;

let BIGNUM_ADD_P448_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_add_p448_windows_tmc); (x,8 * 7); (y,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_add_p448_windows_tmc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_add_p448_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = m /\
                  bignum_from_memory (y,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (m < p_448 /\ n < p_448
                   ==> bignum_from_memory (z,7) s = (m + n) MOD p_448))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_add_p448_windows_tmc bignum_add_p448_tmc
    BIGNUM_ADD_P448_CORRECT);;

let BIGNUM_ADD_P448_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_add_p448_windows_mc); (x,8 * 7); (y,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_add_p448_windows_mc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_add_p448_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = m /\
                  bignum_from_memory (y,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (m < p_448 /\ n < p_448
                   ==> bignum_from_memory (z,7) s = (m + n) MOD p_448))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_ADD_P448_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_add_p448" subroutine_signatures)
    BIGNUM_ADD_P448_CORRECT
    BIGNUM_ADD_P448_EXEC;;

let BIGNUM_ADD_P448_SAFE = time prove
 (`exists f_events.
       forall e z x y pc.
           nonoverlapping (word pc,146) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) (BUTLAST bignum_add_p448_tmc) /\
                    read RIP s = word pc /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 145) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc /\
                         memaccess_inbounds e2 [x,56; y,56; z,56] [z,56]))
               (MAYCHANGE [RIP; RSI; RDX; RAX; RCX; R8; R9; R10; R11] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_ADD_P448_EXEC);;

let BIGNUM_ADD_P448_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_add_p448_tmc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_add_p448_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc stackpointer returnaddress /\
                         memaccess_inbounds e2
                            [x,56; y,56; z,56; stackpointer,8]
                            [z,56; stackpointer,0]))
               (MAYCHANGE [RSP] ,,
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_add_p448_tmc BIGNUM_ADD_P448_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_ADD_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_add_p448_mc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_add_p448_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc stackpointer returnaddress /\
                         memaccess_inbounds e2
                            [x,56; y,56; z,56; stackpointer,8]
                            [z,56; stackpointer,0]))
               (MAYCHANGE [RSP] ,,
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_ADD_P448_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_ADD_P448_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_add_p448_windows_tmc; x,8 * 7; y,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_add_p448_windows_tmc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_add_p448_windows_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc (word_sub stackpointer (word 16))
                                       returnaddress /\
                         memaccess_inbounds e2
                            [x,56; y,56; z,56; word_sub stackpointer (word 16),24]
                            [z,56; word_sub stackpointer (word 16),16]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum(z,7);
                           memory :> bytes(word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_add_p448_windows_tmc bignum_add_p448_tmc
    BIGNUM_ADD_P448_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_ADD_P448_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_add_p448_windows_mc; x,8 * 7; y,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_add_p448_windows_mc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_add_p448_windows_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc (word_sub stackpointer (word 16))
                                       returnaddress /\
                         memaccess_inbounds e2
                            [x,56; y,56; z,56; word_sub stackpointer (word 16),24]
                            [z,56; word_sub stackpointer (word 16),16]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bignum(z,7);
                           memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_ADD_P448_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
