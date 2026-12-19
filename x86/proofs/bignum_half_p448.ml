(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Halving modulo p_448, the field characteristic for curve448.              *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/curve448/bignum_half_p448.o";;
 ****)

let bignum_half_p448_mc = define_assert_from_elf "bignum_half_p448_mc" "x86/curve448/bignum_half_p448.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x46; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x8b; 0x4e; 0x20;  (* MOV (% r9) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x8b; 0x56; 0x28;  (* MOV (% r10) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x8b; 0x5e; 0x30;  (* MOV (% r11) (Memop Quadword (%% (rsi,48))) *)
  0xbe; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 1)) *)
  0x48; 0x21; 0xc6;        (* AND (% rsi) (% rax) *)
  0x48; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% rax) (% rcx) (Imm8 (word 1)) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% rcx) (% rdx) (Imm8 (word 1)) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x4c; 0x0f; 0xac; 0xc2; 0x01;
                           (* SHRD (% rdx) (% r8) (Imm8 (word 1)) *)
  0x48; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rdx) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x49; 0x0f; 0xac; 0xf3; 0x01;
                           (* SHRD (% r11) (% rsi) (Imm8 (word 1)) *)
  0x48; 0xc1; 0xe6; 0x1f;  (* SHL (% rsi) (Imm8 (word 31)) *)
  0x49; 0x29; 0xf0;        (* SUB (% r8) (% rsi) *)
  0x4c; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r11) *)
  0xc3                     (* RET *)
];;

let bignum_half_p448_tmc = define_trimmed "bignum_half_p448_tmc" bignum_half_p448_mc;;

let BIGNUM_HALF_P448_EXEC = X86_MK_CORE_EXEC_RULE bignum_half_p448_tmc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let VAL_WORD_SUBWORD_JOIN_1 = prove
 (`!(h:int64) (l:int64).
        &(val(word_subword (word_join h l:int128) (1,64):int64)):real =
        (&(val l) - &(bitval(bit 0 l)) + &2 pow 64 * &(bitval(bit 0 h))) / &2`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN; DIMINDEX_64; ARITH_LE; ARITH_LT] THEN
  REWRITE_TAC[GSYM VAL_MOD_2] THEN
  MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN MP_TAC(SPEC `l:int64` VAL_BOUND_64) THEN
  SPEC_TAC(`val(h:int64)`,`h:num`) THEN SPEC_TAC(`val(l:int64)`,`l:num`) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:num`; `2`] DIVISION) THEN
  MP_TAC(SPECL [`l:num`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `a = h DIV 2` THEN ABBREV_TAC `b = h MOD 2` THEN
  ABBREV_TAC `c = l DIV 2` THEN ABBREV_TAC `d = l MOD 2` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(2 EXP 64 * h + l) DIV 2 EXP 1 = 2 EXP 64 * a + 2 EXP 63 * b + c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `d:num` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(2 EXP 64 * a + 2 EXP 63 * b + c) MOD 2 EXP 64 = 2 EXP 63 * b + c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `a:num` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `l = c * 2 + d` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let BIGNUM_HALF_P448_LEMMA = prove
 (`!n r b. n < p_448 /\ b <= 1 /\ 2 * r = n + b * p_448
           ==> r = (inverse_mod p_448 2 * n) MOD p_448`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[MOD_UNIQUE] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`n < p_448`; `b <= 1`; `2 * r = n + b * p_448`] THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    MATCH_MP_TAC(NUMBER_RULE
     `(2 * i == 1) (mod p) /\ (2 * r == n) (mod p) ==> (i * n == r) (mod p)`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_2; p_448] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE]]);;

let BIGNUM_HALF_P448_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x75) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST bignum_half_p448_tmc) /\
                  read RIP s = word pc /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = word (pc + 0x74) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       (inverse_mod p_448 2 * n) MOD p_448))
          (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN
  X86_ACCSTEPS_TAC BIGNUM_HALF_P448_EXEC [21;23;25;27] (1--28) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s28" THEN

  (*** It suffices to show twice the result is n + p_448 * (n mod 2) ***)

  MATCH_MP_TAC BIGNUM_HALF_P448_LEMMA THEN
  EXISTS_TAC `bitval(bit 0 (n_0:int64))` THEN
  ASM_REWRITE_TAC[BITVAL_BOUND] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`449`; `&0:real`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
    MP_TAC(SPEC `bit 0 (n_0:int64)` BITVAL_BOUND) THEN
    UNDISCH_TAC `n < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN

  (*** The congruence, using the values of the double-length shifts ***)

  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_1_BITVAL] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD_JOIN_1] THEN
  BOOL_CASES_TAC `bit 0 (n_0:int64)` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_HALF_P448_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_half_p448_tmc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_half_p448_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       (inverse_mod p_448 2 * n) MOD p_448))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_half_p448_tmc BIGNUM_HALF_P448_CORRECT);;

let BIGNUM_HALF_P448_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_half_p448_mc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_half_p448_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       (inverse_mod p_448 2 * n) MOD p_448))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_HALF_P448_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_half_p448_windows_mc = define_from_elf
   "bignum_half_p448_windows_mc" "x86/curve448/bignum_half_p448.obj";;

let bignum_half_p448_windows_tmc = define_trimmed "bignum_half_p448_windows_tmc" bignum_half_p448_windows_mc;;

let BIGNUM_HALF_P448_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_half_p448_windows_tmc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_half_p448_windows_tmc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_half_p448_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       (inverse_mod p_448 2 * n) MOD p_448))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_half_p448_windows_tmc bignum_half_p448_tmc
    BIGNUM_HALF_P448_CORRECT);;

let BIGNUM_HALF_P448_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_half_p448_windows_mc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_half_p448_windows_mc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_half_p448_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       (inverse_mod p_448 2 * n) MOD p_448))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_HALF_P448_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_half_p448" subroutine_signatures)
    BIGNUM_HALF_P448_CORRECT
    BIGNUM_HALF_P448_EXEC;;

let BIGNUM_HALF_P448_SAFE = time prove
 (`exists f_events.
       forall e z x pc.
           nonoverlapping (word pc,117) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) (BUTLAST bignum_half_p448_tmc) /\
                    read RIP s = word pc /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 116) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_HALF_P448_EXEC);;

let BIGNUM_HALF_P448_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_half_p448_tmc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_half_p448_tmc /\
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
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_half_p448_tmc BIGNUM_HALF_P448_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_HALF_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_half_p448_mc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_half_p448_mc /\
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
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_HALF_P448_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_HALF_P448_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_half_p448_windows_tmc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_half_p448_windows_tmc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_half_p448_windows_tmc /\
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
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_half_p448_windows_tmc bignum_half_p448_tmc
    BIGNUM_HALF_P448_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_HALF_P448_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_half_p448_windows_mc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_half_p448_windows_mc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_half_p448_windows_mc /\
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
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_HALF_P448_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
