(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Encoding of point on edwards448 in its compressed form.                   *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;

(**** print_literal_from_elf "x86/curve448/edwards448_encode.o";;
 ****)

let edwards448_encode_mc =
  define_assert_from_elf "edwards448_encode_mc" "x86/curve448/edwards448_encode.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x4c; 0x8b; 0x1e;        (* MOV (% r11) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x46; 0x38;  (* MOV (% rax) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x8b; 0x4e; 0x40;  (* MOV (% rcx) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x8b; 0x56; 0x48;  (* MOV (% rdx) (Memop Quadword (%% (rsi,72))) *)
  0x4c; 0x8b; 0x46; 0x50;  (* MOV (% r8) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x8b; 0x4e; 0x58;  (* MOV (% r9) (Memop Quadword (%% (rsi,88))) *)
  0x4c; 0x8b; 0x56; 0x60;  (* MOV (% r10) (Memop Quadword (%% (rsi,96))) *)
  0x48; 0x8b; 0x76; 0x68;  (* MOV (% rsi) (Memop Quadword (%% (rsi,104))) *)
  0x49; 0x83; 0xe3; 0x01;  (* AND (% r11) (Imm8 (word 1)) *)
  0x49; 0xc1; 0xe3; 0x07;  (* SHL (% r11) (Imm8 (word 7)) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x48; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rdx) *)
  0x4c; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r9) *)
  0x4c; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r10) *)
  0x48; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rsi) *)
  0x44; 0x88; 0x5f; 0x38;  (* MOV (Memop Byte (%% (rdi,56))) (% r11b) *)
  0xc3                     (* RET *)
];;

let edwards448_encode_tmc = define_trimmed "edwards448_encode_tmc" edwards448_encode_mc;;

let EDWARDS448_ENCODE_EXEC = X86_MK_CORE_EXEC_RULE edwards448_encode_tmc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let ed448_encode = new_definition
  `ed448_encode (X,Y) =
        let x = num_of_int(X rem &p_448)
        and y = num_of_int(Y rem &p_448) in
        2 EXP 455 * x MOD 2 + y`;;

let EDWARDS448_ENCODE_CORRECT = prove
 (`!z p x y pc.
      nonoverlapping (word pc,0x47) (z,57)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) (BUTLAST edwards448_encode_tmc) /\
                read RIP s = word pc /\
                C_ARGUMENTS [z; p] s /\
                bignum_pair_from_memory(p,7) s = (x,y))
           (\s. read RIP s = word (pc + 0x46) /\
                (x < p_448 /\ y < p_448
                ==> read (memory :> bytelist(z,57)) s =
                    bytelist_of_num 57 (ed448_encode (&x,&y))))
           (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes(z,57)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `p:int64`; `x:num`; `y:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              PAIR_EQ; bignum_pair_from_memory] THEN
  STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes (p,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes (word_add p (word 56),8 * 7)) s0` THEN
  X86_STEPS_TAC EDWARDS448_ENCODE_EXEC (1--18) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH_BYTELIST_OF_NUM; NUM_OF_BYTELIST_OF_NUM] THEN
  MATCH_MP_TAC(MESON[MOD_LT] `x < e /\ x = y ==> x = y MOD e`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `256 EXP 57 = 2 EXP (8 * 57)`] THEN
    REWRITE_TAC[READ_BYTES_BOUND; READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(z,57)) s18 =
    read (memory :> bytes(z,8 * 7)) s18 +
    2 EXP 448 * read (memory :> bytes(word_add z (word 56),1)) s18`
  SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[ARITH_RULE `57 = 8 * 7 + 1 /\ 448 = 8 * (8 * 7)`] THEN
    REWRITE_TAC[READ_BYTES_COMBINE] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[READ_MEMORY_BYTES_BYTES8] THEN
  CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s18" THEN
  ASM_SIMP_TAC[ed448_encode; INT_OF_NUM_REM; MOD_LT; NUM_OF_INT_OF_NUM] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
  MATCH_MP_TAC(ARITH_RULE
   `b = 2 EXP 7 * c ==> a + 2 EXP 448 * b = 2 EXP 455 * c + a`) THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(1,6)] THEN
  REWRITE_TAC[ARITH_RULE `x + 2 EXP 64 * y = 2 * 2 EXP 63 * y + x`] THEN
  REWRITE_TAC[MOD_MULT_ADD; BIGNUM_OF_WORDLIST_SING] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN CONV_TAC WORD_BLAST);;

let EDWARDS448_ENCODE_NOIBT_SUBROUTINE_CORRECT = prove
 (`!z p x y pc stackpointer returnaddress.
      nonoverlapping (stackpointer,8) (z,57) /\
      nonoverlapping (word pc,LENGTH edwards448_encode_tmc) (z,57)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) edwards448_encode_tmc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                C_ARGUMENTS [z; p] s /\
                bignum_pair_from_memory(p,7) s = (x,y))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                (x < p_448 /\ y < p_448
                ==> read (memory :> bytelist(z,57)) s =
                    bytelist_of_num 57 (ed448_encode (&x,&y))))
           (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,57)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC edwards448_encode_tmc
    EDWARDS448_ENCODE_CORRECT);;

let EDWARDS448_ENCODE_SUBROUTINE_CORRECT = prove
 (`!z p x y pc stackpointer returnaddress.
      nonoverlapping (stackpointer,8) (z,57) /\
      nonoverlapping (word pc,LENGTH edwards448_encode_mc) (z,57)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) edwards448_encode_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                C_ARGUMENTS [z; p] s /\
                bignum_pair_from_memory(p,7) s = (x,y))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                (x < p_448 /\ y < p_448
                ==> read (memory :> bytelist(z,57)) s =
                    bytelist_of_num 57 (ed448_encode (&x,&y))))
           (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,57)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE EDWARDS448_ENCODE_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let edwards448_encode_windows_mc = define_from_elf
   "edwards448_encode_windows_mc" "x86/curve448/edwards448_encode.obj";;

let edwards448_encode_windows_tmc = define_trimmed "edwards448_encode_windows_tmc" edwards448_encode_windows_mc;;

let EDWARDS448_ENCODE_NOIBT_WINDOWS_SUBROUTINE_CORRECT = prove
 (`!z p x y pc stackpointer returnaddress.
      ALL (nonoverlapping (word_sub stackpointer (word 16),16))
          [(word pc,LENGTH edwards448_encode_windows_tmc); (p,8 * 14)] /\
      nonoverlapping (word_sub stackpointer (word 16),24) (z,57) /\
      nonoverlapping (word pc,LENGTH edwards448_encode_windows_tmc) (z,57)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) edwards448_encode_windows_tmc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                WINDOWS_C_ARGUMENTS [z; p] s /\
                bignum_pair_from_memory(p,7) s = (x,y))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                (x < p_448 /\ y < p_448
                ==> read (memory :> bytelist(z,57)) s =
                    bytelist_of_num 57 (ed448_encode (&x,&y))))
           (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,57);
                       memory :> bytes(word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC
    edwards448_encode_windows_tmc edwards448_encode_tmc
    EDWARDS448_ENCODE_CORRECT);;

let EDWARDS448_ENCODE_WINDOWS_SUBROUTINE_CORRECT = prove
 (`!z p x y pc stackpointer returnaddress.
      ALL (nonoverlapping (word_sub stackpointer (word 16),16))
          [(word pc,LENGTH edwards448_encode_windows_mc); (p,8 * 14)] /\
      nonoverlapping (word_sub stackpointer (word 16),24) (z,57) /\
      nonoverlapping (word pc,LENGTH edwards448_encode_windows_mc) (z,57)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) edwards448_encode_windows_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                WINDOWS_C_ARGUMENTS [z; p] s /\
                bignum_pair_from_memory(p,7) s = (x,y))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                (x < p_448 /\ y < p_448
                ==> read (memory :> bytelist(z,57)) s =
                    bytelist_of_num 57 (ed448_encode (&x,&y))))
           (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,57);
                       memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE EDWARDS448_ENCODE_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "edwards448_encode" subroutine_signatures)
    EDWARDS448_ENCODE_CORRECT
    EDWARDS448_ENCODE_EXEC;;

let EDWARDS448_ENCODE_SAFE = time prove
 (`exists f_events.
       forall e z p pc.
           nonoverlapping (word pc,71) (z,57)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc)
                    (BUTLAST edwards448_encode_tmc) /\
                    read RIP s = word pc /\
                    C_ARGUMENTS [z; p] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 70) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p z pc /\
                         memaccess_inbounds e2 [p,112; z,57] [z,57]))
               (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes (z,57)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars EDWARDS448_ENCODE_EXEC);;

let EDWARDS448_ENCODE_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z p pc stackpointer returnaddress.
        nonoverlapping (stackpointer,8) (z,57) /\
        nonoverlapping (word pc,LENGTH edwards448_encode_tmc) (z,57)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) edwards448_encode_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; p] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events p z pc stackpointer returnaddress /\
                      memaccess_inbounds e2 [p,112; z,57; stackpointer,8]
                      [z,57; stackpointer,0]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [memory :> bytes (z,57)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC edwards448_encode_tmc
    EDWARDS448_ENCODE_SAFE THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let EDWARDS448_ENCODE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z p pc stackpointer returnaddress.
        nonoverlapping (stackpointer,8) (z,57) /\
        nonoverlapping (word pc,LENGTH edwards448_encode_mc) (z,57)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) edwards448_encode_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; p] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events p z pc stackpointer returnaddress /\
                      memaccess_inbounds e2 [p,112; z,57; stackpointer,8]
                      [z,57; stackpointer,0]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [memory :> bytes (z,57)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE EDWARDS448_ENCODE_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_ENCODE_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z p pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
        [word pc,LENGTH edwards448_encode_windows_tmc; p,8 * 14] /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,57) /\
        nonoverlapping (word pc,LENGTH edwards448_encode_windows_tmc)
        (z,57)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) edwards448_encode_windows_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [z; p] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events p z pc (word_sub stackpointer (word 16))
                      returnaddress /\
                      memaccess_inbounds e2
                      [p,112; z,57; word_sub stackpointer (word 16),24]
                      [z,57; word_sub stackpointer (word 16),16]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,57);
              memory :> bytes (word_sub stackpointer (word 16),16)])`,
  WINDOWS_X86_WRAP_NOSTACK_TAC
    edwards448_encode_windows_tmc edwards448_encode_tmc
    EDWARDS448_ENCODE_SAFE THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let EDWARDS448_ENCODE_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z p pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
        [word pc,LENGTH edwards448_encode_windows_mc; p,8 * 14] /\
        nonoverlapping (word_sub stackpointer (word 16),24) (z,57) /\
        nonoverlapping (word pc,LENGTH edwards448_encode_windows_mc) (z,57)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) edwards448_encode_windows_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [z; p] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events p z pc (word_sub stackpointer (word 16))
                      returnaddress /\
                      memaccess_inbounds e2
                      [p,112; z,57; word_sub stackpointer (word 16),24]
                      [z,57; word_sub stackpointer (word 16),16]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,57);
              memory :> bytes (word_sub stackpointer (word 16),16)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE EDWARDS448_ENCODE_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
