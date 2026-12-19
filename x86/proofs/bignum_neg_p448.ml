(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Negation modulo p_448, the field characteristic for curve448.             *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/curve448/bignum_neg_p448.o";;
 ****)

let bignum_neg_p448_mc = define_assert_from_elf "bignum_neg_p448_mc" "x86/curve448/bignum_neg_p448.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x49; 0x89; 0xc3;        (* MOV (% r11) (% rax) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x49; 0x09; 0xcb;        (* OR (% r11) (% rcx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x49; 0x09; 0xd3;        (* OR (% r11) (% rdx) *)
  0x4c; 0x8b; 0x46; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rsi,24))) *)
  0x4d; 0x09; 0xc3;        (* OR (% r11) (% r8) *)
  0x4c; 0x8b; 0x4e; 0x20;  (* MOV (% r9) (Memop Quadword (%% (rsi,32))) *)
  0x4d; 0x09; 0xcb;        (* OR (% r11) (% r9) *)
  0x4c; 0x8b; 0x56; 0x28;  (* MOV (% r10) (Memop Quadword (%% (rsi,40))) *)
  0x4d; 0x09; 0xd3;        (* OR (% r11) (% r10) *)
  0x48; 0x8b; 0x76; 0x30;  (* MOV (% rsi) (Memop Quadword (%% (rsi,48))) *)
  0x49; 0x09; 0xf3;        (* OR (% r11) (% rsi) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x4c; 0x31; 0xd9;        (* XOR (% rcx) (% r11) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x4c; 0x31; 0xda;        (* XOR (% rdx) (% r11) *)
  0x48; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x4d; 0x31; 0xd8;        (* XOR (% r8) (% r11) *)
  0x4d; 0x31; 0xd9;        (* XOR (% r9) (% r11) *)
  0x4d; 0x31; 0xda;        (* XOR (% r10) (% r11) *)
  0x4c; 0x31; 0xde;        (* XOR (% rsi) (% r11) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x4c; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r8) *)
  0x4d; 0x11; 0xd9;        (* ADC (% r9) (% r11) *)
  0x4c; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r9) *)
  0x4d; 0x11; 0xda;        (* ADC (% r10) (% r11) *)
  0x4c; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r10) *)
  0x4c; 0x11; 0xde;        (* ADC (% rsi) (% r11) *)
  0x48; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rsi) *)
  0xc3                     (* RET *)
];;

let bignum_neg_p448_tmc = define_trimmed "bignum_neg_p448_tmc" bignum_neg_p448_mc;;

let BIGNUM_NEG_P448_EXEC = X86_MK_CORE_EXEC_RULE bignum_neg_p448_tmc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let BIGNUM_NEG_P448_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x7a) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST bignum_neg_p448_tmc) /\
                  read RIP s = word pc /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = word (pc + 0x79) /\
                  (n <= p_448
                   ==> bignum_from_memory (z,7) s = (p_448 - n) MOD p_448))
          (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN
  X86_ACCSTEPS_TAC BIGNUM_NEG_P448_EXEC [29;31;33;35] (1--36) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s36" THEN

  (*** Reformulate the answer without MOD, as a real number ***)

  SUBGOAL_THEN `(p_448 - n) MOD p_448 = if n = 0 then 0 else p_448 - n`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o lhand o snd) THEN
    UNDISCH_TAC `n <= p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_EQ] THEN
  GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUB; REAL_OF_NUM_CLAUSES; LE_0] THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN

  (*** Now the main congruence, with the mask in terms of n = 0 ***)

  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  EXPAND_TAC "n" THEN REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[CONJ_ACI; COND_SWAP; WORD_XOR_MASK] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_0; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_NEG_P448_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_neg_p448_tmc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_neg_p448_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n <= p_448
                   ==> bignum_from_memory (z,7) s = (p_448 - n) MOD p_448))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_neg_p448_tmc BIGNUM_NEG_P448_CORRECT);;

let BIGNUM_NEG_P448_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_neg_p448_mc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_neg_p448_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n <= p_448
                   ==> bignum_from_memory (z,7) s = (p_448 - n) MOD p_448))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_NEG_P448_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_neg_p448_windows_mc = define_from_elf
   "bignum_neg_p448_windows_mc" "x86/curve448/bignum_neg_p448.obj";;

let bignum_neg_p448_windows_tmc = define_trimmed "bignum_neg_p448_windows_tmc" bignum_neg_p448_windows_mc;;

let BIGNUM_NEG_P448_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_neg_p448_windows_tmc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_neg_p448_windows_tmc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_neg_p448_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n <= p_448
                   ==> bignum_from_memory (z,7) s = (p_448 - n) MOD p_448))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_neg_p448_windows_tmc bignum_neg_p448_tmc
    BIGNUM_NEG_P448_CORRECT);;

let BIGNUM_NEG_P448_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_neg_p448_windows_mc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_neg_p448_windows_mc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_neg_p448_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n <= p_448
                   ==> bignum_from_memory (z,7) s = (p_448 - n) MOD p_448))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_NEG_P448_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_neg_p448" subroutine_signatures)
    BIGNUM_NEG_P448_CORRECT
    BIGNUM_NEG_P448_EXEC;;

let BIGNUM_NEG_P448_SAFE = time prove
 (`exists f_events.
       forall e z x pc.
           nonoverlapping (word pc,122) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) (BUTLAST bignum_neg_p448_tmc) /\
                    read RIP s = word pc /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 121) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_NEG_P448_EXEC);;

let BIGNUM_NEG_P448_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_neg_p448_tmc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_neg_p448_tmc /\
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
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_neg_p448_tmc BIGNUM_NEG_P448_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_NEG_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_neg_p448_mc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_neg_p448_mc /\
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
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_NEG_P448_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_NEG_P448_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_neg_p448_windows_tmc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_neg_p448_windows_tmc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_neg_p448_windows_tmc /\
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
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_neg_p448_windows_tmc bignum_neg_p448_tmc
    BIGNUM_NEG_P448_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_NEG_P448_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_neg_p448_windows_mc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_neg_p448_windows_mc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_neg_p448_windows_mc /\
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
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_NEG_P448_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
