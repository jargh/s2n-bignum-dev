(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Optional negation modulo p_448, field characteristic for curve448.        *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/curve448/bignum_optneg_p448.o";;
 ****)

let bignum_optneg_p448_mc = define_assert_from_elf "bignum_optneg_p448_mc" "x86/curve448/bignum_optneg_p448.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x48; 0x8b; 0x02;        (* MOV (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x8b; 0x4a; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x4c; 0x8b; 0x42; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x09; 0xc0;        (* OR (% rax) (% r8) *)
  0x4c; 0x8b; 0x4a; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x09; 0xc8;        (* OR (% rax) (% r9) *)
  0x4c; 0x8b; 0x52; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x09; 0xd0;        (* OR (% rax) (% r10) *)
  0x4c; 0x8b; 0x5a; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rdx,40))) *)
  0x4c; 0x09; 0xd8;        (* OR (% rax) (% r11) *)
  0x48; 0x0b; 0x42; 0x30;  (* OR (% rax) (Memop Quadword (%% (rdx,48))) *)
  0x48; 0x85; 0xf6;        (* TEST (% rsi) (% rsi) *)
  0x48; 0x0f; 0x44; 0xc6;  (* CMOVE (% rax) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x8b; 0x32;        (* MOV (% rsi) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x8b; 0x52; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rdx,48))) *)
  0x48; 0x31; 0xc6;        (* XOR (% rsi) (% rax) *)
  0x48; 0x89; 0x37;        (* MOV (Memop Quadword (%% (rdi,0))) (% rsi) *)
  0x48; 0x31; 0xc1;        (* XOR (% rcx) (% rax) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x49; 0x31; 0xc0;        (* XOR (% r8) (% rax) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x48; 0x89; 0xc6;        (* MOV (% rsi) (% rax) *)
  0x48; 0xc1; 0xe6; 0x20;  (* SHL (% rsi) (Imm8 (word 32)) *)
  0x49; 0x31; 0xc1;        (* XOR (% r9) (% rax) *)
  0x49; 0x31; 0xc2;        (* XOR (% r10) (% rax) *)
  0x49; 0x31; 0xc3;        (* XOR (% r11) (% rax) *)
  0x48; 0x31; 0xc2;        (* XOR (% rdx) (% rax) *)
  0x49; 0x01; 0xf1;        (* ADD (% r9) (% rsi) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0x48; 0x11; 0xc2;        (* ADC (% rdx) (% rax) *)
  0x48; 0x89; 0x57; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rdx) *)
  0xc3                     (* RET *)
];;

let bignum_optneg_p448_tmc = define_trimmed "bignum_optneg_p448_tmc" bignum_optneg_p448_mc;;

let BIGNUM_OPTNEG_P448_EXEC = X86_MK_CORE_EXEC_RULE bignum_optneg_p448_tmc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let BIGNUM_OPTNEG_P448_CORRECT = time prove
 (`!z q x n pc.
        nonoverlapping (word pc,0x82) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST bignum_optneg_p448_tmc) /\
                  read RIP s = word pc /\
                  C_ARGUMENTS [z; q; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = word (pc + 0x81) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       if ~(q = word 0) then (p_448 - n) MOD p_448 else n))
          (MAYCHANGE [RIP; RSI; RDX; RAX; RCX; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `q:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN
  X86_ACCSTEPS_TAC BIGNUM_OPTNEG_P448_EXEC [31;33;35;37] (1--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s38" THEN

  (*** Split on whether q is zero and simplify the mask accordingly ***)

  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_CASES_TAC `q:int64 = word 0` THEN
  ASM_REWRITE_TAC[VAL_EQ_0; BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[WORD_XOR_0] THEN DISCH_TAC THENL
   [GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
      UNDISCH_TAC `n < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** The negation case, reformulating the answer without MOD ***)

  SUBGOAL_THEN `(p_448 - n) MOD p_448 = if n = 0 then 0 else p_448 - n`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o lhand o snd) THEN
    UNDISCH_TAC `n < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_EQ] THEN
  GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUB; REAL_OF_NUM_CLAUSES; LE_0; LT_IMP_LE] THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
  EXPAND_TAC "n" THEN REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[CONJ_ACI; COND_SWAP; WORD_XOR_MASK] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_0; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_OPTNEG_P448_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z q x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_optneg_p448_tmc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_optneg_p448_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; q; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       if ~(q = word 0) then (p_448 - n) MOD p_448 else n))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_optneg_p448_tmc BIGNUM_OPTNEG_P448_CORRECT);;

let BIGNUM_OPTNEG_P448_SUBROUTINE_CORRECT = time prove
 (`!z q x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH bignum_optneg_p448_mc) (z,8 * 7) /\
        nonoverlapping (stackpointer,8) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_optneg_p448_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; q; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       if ~(q = word 0) then (p_448 - n) MOD p_448 else n))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_OPTNEG_P448_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_optneg_p448_windows_mc = define_from_elf
   "bignum_optneg_p448_windows_mc" "x86/curve448/bignum_optneg_p448.obj";;

let bignum_optneg_p448_windows_tmc = define_trimmed "bignum_optneg_p448_windows_tmc" bignum_optneg_p448_windows_mc;;

let BIGNUM_OPTNEG_P448_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z q x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_optneg_p448_windows_tmc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_optneg_p448_windows_tmc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_optneg_p448_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; q; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       if ~(q = word 0) then (p_448 - n) MOD p_448 else n))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_optneg_p448_windows_tmc bignum_optneg_p448_tmc
    BIGNUM_OPTNEG_P448_CORRECT);;

let BIGNUM_OPTNEG_P448_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z q x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH bignum_optneg_p448_windows_mc); (x,8 * 7)] /\
        nonoverlapping (word pc,LENGTH bignum_optneg_p448_windows_mc) (z,8 * 7) /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_optneg_p448_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; q; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       if ~(q = word 0) then (p_448 - n) MOD p_448 else n))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_OPTNEG_P448_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_optneg_p448" subroutine_signatures)
    BIGNUM_OPTNEG_P448_CORRECT
    BIGNUM_OPTNEG_P448_EXEC;;

let BIGNUM_OPTNEG_P448_SAFE = time prove
 (`exists f_events.
       forall e z q x pc.
           nonoverlapping (word pc,130) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) (BUTLAST bignum_optneg_p448_tmc) /\
                    read RIP s = word pc /\
                    C_ARGUMENTS [z; q; x] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 129) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (MAYCHANGE [RIP; RSI; RDX; RAX; RCX; R8; R9; R10; R11] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_OPTNEG_P448_EXEC);;

let BIGNUM_OPTNEG_P448_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z q x pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_optneg_p448_tmc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_optneg_p448_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; q; x] s /\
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
  X86_PROMOTE_RETURN_NOSTACK_TAC bignum_optneg_p448_tmc BIGNUM_OPTNEG_P448_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_OPTNEG_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z q x pc stackpointer returnaddress.
           nonoverlapping (word pc,LENGTH bignum_optneg_p448_mc) (z,8 * 7) /\
           nonoverlapping (stackpointer,8) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_optneg_p448_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; q; x] s /\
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
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_OPTNEG_P448_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_OPTNEG_P448_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z q x pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_optneg_p448_windows_tmc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_optneg_p448_windows_tmc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_optneg_p448_windows_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; q; x] s /\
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
  WINDOWS_X86_WRAP_NOSTACK_TAC bignum_optneg_p448_windows_tmc bignum_optneg_p448_tmc
    BIGNUM_OPTNEG_P448_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_OPTNEG_P448_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z q x pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
               [word pc,LENGTH bignum_optneg_p448_windows_mc; x,8 * 7] /\
           nonoverlapping (word pc,LENGTH bignum_optneg_p448_windows_mc) (z,8 * 7) /\
           nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 7)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_optneg_p448_windows_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; q; x] s /\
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
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_OPTNEG_P448_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
