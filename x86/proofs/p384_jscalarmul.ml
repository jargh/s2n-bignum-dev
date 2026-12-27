(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Jacobian scalar multiplication for NIST P-384 by signed odd 6-bit         *)
(* windows in tangent coordinates (x86, BMI2 + ADX for the field routines,   *)
(* AVX2 for the table lookups). The main code recodes the scalar and calls   *)
(* local routines: the 64 digit bytes (digits), the table of the 32 odd      *)
(* multiples at one common scale F (table, calling conj), its byte planes    *)
(* (planes, calling transposeP), the 32 lookups of a batch of digits         *)
(* (select, calling selrows and transposeS), the start, the windows of a     *)
(* batch (windows, calling window: five tangent doublings dbltan, a doubling *)
(* dbl, optneg and the mixed addition madd) and the end. All field           *)
(* operations are calls of local routines: byte-identical copies of          *)
(* bignum_mul_p384, bignum_sqr_p384, bignum_add_p384, bignum_sub_p384,       *)
(* bignum_neg_p384, bignum_half_p384, bignum_triple_p384 and                 *)
(* bignum_optneg_p384, and fused routines with one fold3 reduction (dot      *)
(* a*b + c*d, dotsq a*b + c^2, sqr2dot a^2 + 2*b*c, sqrplus a^2 + 2*s,       *)
(* negsqr -a^2) and lazyadd a + b. The routines' results are the let-chains  *)
(* of x86/proofs/utils/p384_jscalarmul_tangent.ml, whose mathematics gives   *)
(* the final theorem (JSM_MAIN_MATH).                                        *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/p384_jscalarmul_tangent.ml";;
needs "x86/proofs/bignum_mul_p384.ml";;
needs "x86/proofs/bignum_sqr_p384.ml";;
needs "x86/proofs/bignum_add_p384.ml";;
needs "x86/proofs/bignum_sub_p384.ml";;
needs "x86/proofs/bignum_neg_p384.ml";;
needs "x86/proofs/bignum_half_p384.ml";;
needs "x86/proofs/bignum_triple_p384.ml";;
needs "x86/proofs/bignum_optneg_p384.ml";;

(* ------------------------------------------------------------------------- *)
(* Code.                                                                     *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "x86/p384/p384_jscalarmul.o";;
 ****)

let p384_jscalarmul_mc = define_assert_from_elf "p384_jscalarmul_mc" "x86/p384/p384_jscalarmul.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x81; 0xec; 0xc8; 0x19; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 6600)) *)
  0x48; 0x89; 0x3c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rdi) *)
  0x48; 0x89; 0x54; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rdx) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x8b; 0x66; 0x20;  (* MOV (% r12) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x8b; 0x6e; 0x28;  (* MOV (% r13) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x4c; 0x89; 0xc9;        (* MOV (% rcx) (% r9) *)
  0x4c; 0x89; 0xd2;        (* MOV (% rdx) (% r10) *)
  0x4c; 0x89; 0xdd;        (* MOV (% rbp) (% r11) *)
  0x4c; 0x89; 0xe7;        (* MOV (% rdi) (% r12) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x49; 0xbe; 0x73; 0x29; 0xc5; 0xcc; 0x6a; 0x19; 0xec; 0xec;
                           (* MOV (% r14) (Imm64 (word 17072048233947408755)) *)
  0x4c; 0x29; 0xf3;        (* SUB (% rbx) (% r14) *)
  0x49; 0xbe; 0x7a; 0xa7; 0xb0; 0x48; 0xb2; 0x0d; 0x1a; 0x58;
                           (* MOV (% r14) (Imm64 (word 6348401684107011962)) *)
  0x4c; 0x19; 0xf1;        (* SBB (% rcx) (% r14) *)
  0x49; 0xbe; 0xdf; 0x2d; 0x37; 0xf4; 0x81; 0x4d; 0x63; 0xc7;
                           (* MOV (% r14) (Imm64 (word 14367412456785391071)) *)
  0x4c; 0x19; 0xf2;        (* SBB (% rdx) (% r14) *)
  0x48; 0x83; 0xdd; 0xff;  (* SBB (% rbp) (Imm8 (word 255)) *)
  0x48; 0x83; 0xdf; 0xff;  (* SBB (% rdi) (Imm8 (word 255)) *)
  0x48; 0x83; 0xd8; 0xff;  (* SBB (% rax) (Imm8 (word 255)) *)
  0x4c; 0x0f; 0x43; 0xc3;  (* CMOVAE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x43; 0xc9;  (* CMOVAE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x43; 0xd2;  (* CMOVAE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x43; 0xdd;  (* CMOVAE (% r11) (% rbp) *)
  0x4c; 0x0f; 0x43; 0xe7;  (* CMOVAE (% r12) (% rdi) *)
  0x4c; 0x0f; 0x43; 0xe8;  (* CMOVAE (% r13) (% rax) *)
  0x48; 0xbb; 0x73; 0x29; 0xc5; 0xcc; 0x6a; 0x19; 0xec; 0xec;
                           (* MOV (% rbx) (Imm64 (word 17072048233947408755)) *)
  0x48; 0xb9; 0x7a; 0xa7; 0xb0; 0x48; 0xb2; 0x0d; 0x1a; 0x58;
                           (* MOV (% rcx) (Imm64 (word 6348401684107011962)) *)
  0x48; 0xba; 0xdf; 0x2d; 0x37; 0xf4; 0x81; 0x4d; 0x63; 0xc7;
                           (* MOV (% rdx) (Imm64 (word 14367412456785391071)) *)
  0x48; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm32 (word 4294967295)) *)
  0x48; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdi) (Imm32 (word 4294967295)) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x4c; 0x29; 0xc3;        (* SUB (% rbx) (% r8) *)
  0x4c; 0x19; 0xc9;        (* SBB (% rcx) (% r9) *)
  0x4c; 0x19; 0xd2;        (* SBB (% rdx) (% r10) *)
  0x4c; 0x19; 0xdd;        (* SBB (% rbp) (% r11) *)
  0x4c; 0x19; 0xe7;        (* SBB (% rdi) (% r12) *)
  0x4c; 0x19; 0xe8;        (* SBB (% rax) (% r13) *)
  0x45; 0x89; 0xc6;        (* MOV (% r14d) (% r8d) *)
  0x41; 0x83; 0xe6; 0x01;  (* AND (% r14d) (Imm8 (word 1)) *)
  0x49; 0x83; 0xee; 0x01;  (* SUB (% r14) (Imm8 (word 1)) *)
  0x4c; 0x89; 0x74; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r14) *)
  0x4d; 0x89; 0xc7;        (* MOV (% r15) (% r8) *)
  0x4c; 0x0f; 0x42; 0xc3;  (* CMOVB (% r8) (% rbx) *)
  0x49; 0x0f; 0x42; 0xdf;  (* CMOVB (% rbx) (% r15) *)
  0x4d; 0x89; 0xcf;        (* MOV (% r15) (% r9) *)
  0x4c; 0x0f; 0x42; 0xc9;  (* CMOVB (% r9) (% rcx) *)
  0x49; 0x0f; 0x42; 0xcf;  (* CMOVB (% rcx) (% r15) *)
  0x4d; 0x89; 0xd7;        (* MOV (% r15) (% r10) *)
  0x4c; 0x0f; 0x42; 0xd2;  (* CMOVB (% r10) (% rdx) *)
  0x49; 0x0f; 0x42; 0xd7;  (* CMOVB (% rdx) (% r15) *)
  0x4d; 0x89; 0xdf;        (* MOV (% r15) (% r11) *)
  0x4c; 0x0f; 0x42; 0xdd;  (* CMOVB (% r11) (% rbp) *)
  0x49; 0x0f; 0x42; 0xef;  (* CMOVB (% rbp) (% r15) *)
  0x4d; 0x89; 0xe7;        (* MOV (% r15) (% r12) *)
  0x4c; 0x0f; 0x42; 0xe7;  (* CMOVB (% r12) (% rdi) *)
  0x49; 0x0f; 0x42; 0xff;  (* CMOVB (% rdi) (% r15) *)
  0x4d; 0x89; 0xef;        (* MOV (% r15) (% r13) *)
  0x4c; 0x0f; 0x42; 0xe8;  (* CMOVB (% r13) (% rax) *)
  0x49; 0x0f; 0x42; 0xc7;  (* CMOVB (% rax) (% r15) *)
  0x49; 0x89; 0xde;        (* MOV (% r14) (% rbx) *)
  0x49; 0xc1; 0xee; 0x08;  (* SHR (% r14) (Imm8 (word 8)) *)
  0x49; 0x09; 0xce;        (* OR (% r14) (% rcx) *)
  0x49; 0x09; 0xd6;        (* OR (% r14) (% rdx) *)
  0x49; 0x09; 0xee;        (* OR (% r14) (% rbp) *)
  0x49; 0x09; 0xfe;        (* OR (% r14) (% rdi) *)
  0x49; 0x09; 0xc6;        (* OR (% r14) (% rax) *)
  0x49; 0xbf; 0x73; 0x29; 0xc5; 0xcc; 0x6a; 0x19; 0xec; 0xec;
                           (* MOV (% r15) (Imm64 (word 17072048233947408755)) *)
  0x49; 0x01; 0xdf;        (* ADD (% r15) (% rbx) *)
  0x49; 0x83; 0xfe; 0x01;  (* CMP (% r14) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0x42; 0xc7;  (* CMOVB (% r8) (% r15) *)
  0x49; 0xbf; 0x7a; 0xa7; 0xb0; 0x48; 0xb2; 0x0d; 0x1a; 0x58;
                           (* MOV (% r15) (Imm64 (word 6348401684107011962)) *)
  0x4d; 0x0f; 0x42; 0xcf;  (* CMOVB (% r9) (% r15) *)
  0x49; 0xbf; 0xdf; 0x2d; 0x37; 0xf4; 0x81; 0x4d; 0x63; 0xc7;
                           (* MOV (% r15) (Imm64 (word 14367412456785391071)) *)
  0x4d; 0x0f; 0x42; 0xd7;  (* CMOVB (% r10) (% r15) *)
  0x49; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r15) (Imm32 (word 4294967295)) *)
  0x4d; 0x0f; 0x42; 0xdf;  (* CMOVB (% r11) (% r15) *)
  0x49; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r15) (Imm32 (word 4294967295)) *)
  0x4d; 0x0f; 0x42; 0xe7;  (* CMOVB (% r12) (% r15) *)
  0x49; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r15) (Imm32 (word 4294967295)) *)
  0x4d; 0x0f; 0x42; 0xef;  (* CMOVB (% r13) (% r15) *)
  0x4d; 0x19; 0xff;        (* SBB (% r15) (% r15) *)
  0x4c; 0x31; 0x7c; 0x24; 0x10;
                           (* XOR (Memop Quadword (%% (rsp,16))) (% r15) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xe3; 0x01;
                           (* SHRD (% r11) (% r12) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xec; 0x01;
                           (* SHRD (% r12) (% r13) (Imm8 (word 1)) *)
  0x49; 0xd1; 0xed;        (* SHR (% r13) (Imm8 (word 1)) *)
  0x49; 0x0f; 0xba; 0xed; 0x3f;
                           (* BTS (% r13) (Imm8 (word 63)) *)
  0x4c; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r13) *)
  0x48; 0x8d; 0x7c; 0x24; 0x48;
                           (* LEA (% rdi) (%% (rsp,72)) *)
  0x48; 0x8d; 0x74; 0x24; 0x18;
                           (* LEA (% rsi) (%% (rsp,24)) *)
  0xe8; 0xf6; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 246)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,448)) *)
  0x48; 0x8b; 0x74; 0x24; 0x08;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,3520)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,136)) *)
  0xe8; 0x3c; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 316)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3520)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,448)) *)
  0xe8; 0x7f; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6271)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,448)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,3520)) *)
  0x48; 0x8d; 0x54; 0x24; 0x68;
                           (* LEA (% rdx) (%% (rsp,104)) *)
  0xe8; 0xfc; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7676)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,3424)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,136)) *)
  0xe8; 0xbe; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9918)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,448)) *)
  0x48; 0x8d; 0x54; 0x24; 0x68;
                           (* LEA (% rdx) (%% (rsp,104)) *)
  0xb9; 0x1f; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 31)) *)
  0xe8; 0xb6; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10166)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,448)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,3520)) *)
  0x48; 0x8d; 0x54; 0x24; 0x48;
                           (* LEA (% rdx) (%% (rsp,72)) *)
  0xe8; 0xa6; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7590)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,448)) *)
  0x48; 0x8d; 0x54; 0x24; 0x48;
                           (* LEA (% rdx) (%% (rsp,72)) *)
  0xb9; 0x20; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 32)) *)
  0xe8; 0x7d; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10109)) *)
  0x48; 0x8b; 0x3c; 0x24;  (* MOV (% rdi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,136)) *)
  0x48; 0x8b; 0x4c; 0x24; 0x10;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,16))) *)
  0xe8; 0xe9; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10985)) *)
  0x48; 0x81; 0xc4; 0xc8; 0x19; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 6600)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x5e; 0x20;  (* MOV (% rbx) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x8b; 0x6e; 0x28;  (* MOV (% rbp) (Memop Quadword (%% (rsi,40))) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x44; 0x89; 0xc0;        (* MOV (% eax) (% r8d) *)
  0x83; 0xe0; 0x3f;        (* AND (% eax) (Imm8 (word 63)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0xc1; 0xe9; 0x05;        (* SHR (% ecx) (Imm8 (word 5)) *)
  0x83; 0xe9; 0x01;        (* SUB (% ecx) (Imm8 (word 1)) *)
  0x89; 0xca;              (* MOV (% edx) (% ecx) *)
  0x83; 0xe2; 0x1f;        (* AND (% edx) (Imm8 (word 31)) *)
  0x31; 0xd0;              (* XOR (% eax) (% edx) *)
  0x83; 0xe0; 0x1f;        (* AND (% eax) (Imm8 (word 31)) *)
  0x81; 0xe1; 0x80; 0x00; 0x00; 0x00;
                           (* AND (% ecx) (Imm32 (word 128)) *)
  0x09; 0xc8;              (* OR (% eax) (% ecx) *)
  0x88; 0x04; 0x37;        (* MOV (Memop Byte (%%% (rdi,0,rsi))) (% al) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x06;
                           (* SHRD (% r8) (% r9) (Imm8 (word 6)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x06;
                           (* SHRD (% r9) (% r10) (Imm8 (word 6)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x06;
                           (* SHRD (% r10) (% r11) (Imm8 (word 6)) *)
  0x49; 0x0f; 0xac; 0xdb; 0x06;
                           (* SHRD (% r11) (% rbx) (Imm8 (word 6)) *)
  0x48; 0x0f; 0xac; 0xeb; 0x06;
                           (* SHRD (% rbx) (% rbp) (Imm8 (word 6)) *)
  0x48; 0xc1; 0xed; 0x06;  (* SHR (% rbp) (Imm8 (word 6)) *)
  0x48; 0x83; 0xc6; 0x01;  (* ADD (% rsi) (Imm8 (word 1)) *)
  0x48; 0x83; 0xfe; 0x40;  (* CMP (% rsi) (Imm8 (word 64)) *)
  0x75; 0xb6;              (* JNE (Imm8 (word 182)) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x48; 0x83; 0xec; 0x08;  (* SUB (% rsp) (Imm8 (word 8)) *)
  0x48; 0x89; 0xf3;        (* MOV (% rbx) (% rsi) *)
  0x48; 0x89; 0xfd;        (* MOV (% rbp) (% rdi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x49; 0x89; 0xcd;        (* MOV (% r13) (% rcx) *)
  0x49; 0xc7; 0x84; 0x24; 0xd0; 0x0b; 0x00; 0x00; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (r12,3024))) (Imm32 (word 2)) *)
  0x49; 0xc7; 0x84; 0x24; 0xd8; 0x0b; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (r12,3032))) (Imm32 (word 0)) *)
  0x49; 0xc7; 0x84; 0x24; 0xe0; 0x0b; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (r12,3040))) (Imm32 (word 0)) *)
  0x49; 0xc7; 0x84; 0x24; 0xe8; 0x0b; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (r12,3048))) (Imm32 (word 0)) *)
  0x49; 0xc7; 0x84; 0x24; 0xf0; 0x0b; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (r12,3056))) (Imm32 (word 0)) *)
  0x49; 0xc7; 0x84; 0x24; 0xf8; 0x0b; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (r12,3064))) (Imm32 (word 0)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0xe8; 0x7b; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11899)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (r12,48)) *)
  0x48; 0x8d; 0x73; 0x30;  (* LEA (% rsi) (%% (rbx,48)) *)
  0x49; 0x8d; 0x94; 0x24; 0xd0; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,3024)) *)
  0xe8; 0x6e; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10862)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (r12,96)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0xe8; 0x57; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11863)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0xe8; 0x4b; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11851)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,144)) *)
  0x49; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (r12,48)) *)
  0xe8; 0x39; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11833)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0xf4; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12788)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0xe8; 0x4b; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13131)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (r12,96)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,144)) *)
  0x48; 0x8d; 0x13;        (* LEA (% rdx) (%% (rbx,0)) *)
  0xe8; 0x06; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10758)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0xe8; 0xec; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11756)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0xa3; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12707)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,240)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0x89; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12681)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0x49; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,192)) *)
  0xe8; 0x6f; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12655)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,288)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0x55; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12629)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,240)) *)
  0xe8; 0x74; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10612)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,288)) *)
  0xe8; 0x5a; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11610)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,144)) *)
  0xe8; 0x45; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11589)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,144)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x38; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10552)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (r12,96)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,240)) *)
  0xe8; 0xe6; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12518)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0xe8; 0x03; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11523)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,336)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,288)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0xf3; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10483)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,144)) *)
  0xe8; 0xa2; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12450)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,144)) *)
  0xe8; 0x89; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12425)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,336)) *)
  0xe8; 0x70; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12400)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0xbb; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12219)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,384)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,144)) *)
  0xe8; 0x40; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12352)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,432)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,240)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,336)) *)
  0xe8; 0x5b; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10331)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x94; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,384)) *)
  0xe8; 0x3e; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10302)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,240)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,432)) *)
  0xe8; 0x4b; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12107)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,336)) *)
  0xe8; 0xcc; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12236)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,336)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,240)) *)
  0x49; 0x8d; 0x4c; 0x24; 0x60;
                           (* LEA (% rcx) (%% (r12,96)) *)
  0x4d; 0x8d; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,192)) *)
  0xe8; 0x95; 0x32; 0x00; 0x00;
                           (* CALL (Imm32 (word 12949)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (r12,96)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0xe8; 0xbf; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11199)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0xb2; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10162)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,384)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,336)) *)
  0xe8; 0x94; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11156)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,480)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,240)) *)
  0xe8; 0x48; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12104)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,384)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,480)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,240)) *)
  0xe8; 0x2b; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12075)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,480)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,240)) *)
  0xe8; 0x0e; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12046)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,336)) *)
  0x49; 0x8d; 0x8c; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,480)) *)
  0xe8; 0x09; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16393)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (r12,96)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,336)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,240)) *)
  0x49; 0x8d; 0x8c; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,480)) *)
  0xe8; 0x34; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14644)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,336)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,240)) *)
  0xe8; 0xe4; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10980)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,480)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,336)) *)
  0xe8; 0xd0; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9936)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,384)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0xe8; 0xb5; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10933)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,528)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,480)) *)
  0xe8; 0x69; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11881)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,384)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,528)) *)
  0x49; 0x8d; 0x94; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,480)) *)
  0xe8; 0x4c; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11852)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,528)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0x97; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11671)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,576)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,480)) *)
  0xe8; 0x18; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11800)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,624)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,528)) *)
  0x49; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,576)) *)
  0xe8; 0x33; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9779)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,528)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,336)) *)
  0xe8; 0x15; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10773)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,336)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,624)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0xe8; 0x2b; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11563)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,624)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,336)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,576)) *)
  0xe8; 0x11; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14353)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (r12,96)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,336)) *)
  0xe8; 0xc4; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10692)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,576)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0xb3; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9651)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,672)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,624)) *)
  0xe8; 0x95; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10645)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,720)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,240)) *)
  0xe8; 0x81; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9601)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,672)) *)
  0x49; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,576)) *)
  0xe8; 0x2c; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11564)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,672)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,240)) *)
  0x49; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,576)) *)
  0xe8; 0x0f; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11535)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,672)) *)
  0x49; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,576)) *)
  0xe8; 0xf2; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11506)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,576)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0x49; 0x8d; 0x94; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,624)) *)
  0x49; 0x8d; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,240)) *)
  0xe8; 0xed; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15853)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (r12,96)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,720)) *)
  0xe8; 0xed; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10477)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,768)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,144)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0xdc; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9436)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,144)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0xc6; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9414)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,336)) *)
  0x49; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,576)) *)
  0xe8; 0xad; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9389)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,816)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,480)) *)
  0x49; 0x8d; 0x94; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,768)) *)
  0xe8; 0x58; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11352)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,864)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,768)) *)
  0xe8; 0x3b; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11323)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,912)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,144)) *)
  0xe8; 0x1e; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11294)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,960)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,816)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,912)) *)
  0xe8; 0x39; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9273)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1008)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,864)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x20; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9248)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1056)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,960)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1008)) *)
  0xe8; 0x03; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9219)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1104)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,720)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0xe9; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9193)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (r12,96)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1056)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1056)) *)
  0xe8; 0xf9; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 11001)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1056)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0xe8; 0xb4; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10164)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1152)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,432)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1104)) *)
  0xe8; 0xa0; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9120)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,432)) *)
  0x49; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (r12,96)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1056)) *)
  0xe8; 0x86; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9094)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1200)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,768)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1056)) *)
  0xe8; 0x69; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9065)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,768)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1152)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,432)) *)
  0xe8; 0x4c; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9036)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1248)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,480)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1056)) *)
  0xe8; 0x2f; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9007)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,480)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,912)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1008)) *)
  0xe8; 0x12; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 8978)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1296)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x70; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1392)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1152)) *)
  0x4d; 0x8d; 0x84; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,480)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,1248)) *)
  0x4d; 0x8d; 0x94; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% r10) (%% (r12,1200)) *)
  0x4d; 0x8d; 0x9c; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% r11) (%% (r12,768)) *)
  0xe8; 0xbd; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3517)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,480)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1104)) *)
  0xe8; 0xb0; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8880)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,480)) *)
  0xe8; 0xd8; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10968)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,480)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,144)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1056)) *)
  0xe8; 0x7e; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8830)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,144)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,432)) *)
  0xe8; 0x61; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8801)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,432)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1056)) *)
  0xe8; 0x44; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8772)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,384)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x94; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,960)) *)
  0xe8; 0x2b; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8747)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,816)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1008)) *)
  0xe8; 0x12; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8722)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,528)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,336)) *)
  0xe8; 0x3a; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10810)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1008)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xd0; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1488)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1152)) *)
  0x4d; 0x8d; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,384)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,432)) *)
  0x4d; 0x8d; 0x94; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% r10) (%% (r12,1200)) *)
  0x4d; 0x8d; 0x9c; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% r11) (%% (r12,768)) *)
  0xe8; 0xa8; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3240)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,336)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1104)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,192)) *)
  0x4d; 0x8d; 0x04; 0x24;  (* LEA (% r8) (%% (r12,0)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,432)) *)
  0x4d; 0x8d; 0x94; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% r10) (%% (r12,480)) *)
  0x4d; 0x8d; 0x9c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% r11) (%% (r12,144)) *)
  0xe8; 0x67; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3175)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,864)) *)
  0x49; 0x8d; 0x94; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,960)) *)
  0xe8; 0x5e; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8542)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,576)) *)
  0xe8; 0x40; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9536)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,432)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,672)) *)
  0x49; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,192)) *)
  0xe8; 0x2c; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8492)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,528)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x41; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10305)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,528)) *)
  0xe8; 0xfd; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9469)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,672)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,432)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0xed; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8429)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,816)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,624)) *)
  0x49; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,576)) *)
  0x49; 0x8d; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,240)) *)
  0xe8; 0xfa; 0x32; 0x00; 0x00;
                           (* CALL (Imm32 (word 13050)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,672)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1200)) *)
  0xe8; 0x73; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10355)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,576)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,672)) *)
  0x49; 0x8d; 0x94; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,480)) *)
  0xe8; 0x56; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10326)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,624)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,240)) *)
  0x49; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,576)) *)
  0xe8; 0x71; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8305)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,864)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,816)) *)
  0xe8; 0x53; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9299)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,912)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,672)) *)
  0x49; 0x8d; 0x94; 0x24; 0x70; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1392)) *)
  0xe8; 0x07; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10247)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,960)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,624)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,912)) *)
  0xe8; 0x22; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8226)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1248)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,864)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,432)) *)
  0xe8; 0xcd; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10189)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,864)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,432)) *)
  0xe8; 0xb0; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10160)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1248)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,864)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0xcf; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8143)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1584)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,672)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1296)) *)
  0xe8; 0x7a; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10106)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1632)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,960)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x95; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8085)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1680)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1200)) *)
  0xe8; 0x40; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10048)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1728)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1632)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1680)) *)
  0xe8; 0x5b; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8027)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1776)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,480)) *)
  0xe8; 0x06; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 9990)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1824)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1008)) *)
  0xe8; 0xe9; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9961)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1872)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,336)) *)
  0xe8; 0xcc; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9932)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1920)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1728)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1776)) *)
  0xe8; 0xe7; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7911)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1968)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1872)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1824)) *)
  0xe8; 0xca; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7882)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2016)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0x70; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1392)) *)
  0xe8; 0x75; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9845)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2064)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0xd0; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1488)) *)
  0xe8; 0x58; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9816)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x40; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2112)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1920)) *)
  0x49; 0x8d; 0x94; 0x24; 0xe0; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2016)) *)
  0xe8; 0x73; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7795)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x70; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2160)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xb0; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1968)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2064)) *)
  0xe8; 0x56; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7766)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xa0; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2208)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1296)) *)
  0xe8; 0x01; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9729)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xd0; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2256)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1104)) *)
  0xe8; 0xe4; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9700)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2304)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x40; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2112)) *)
  0x49; 0x8d; 0x94; 0x24; 0xa0; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2208)) *)
  0xe8; 0xff; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7679)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x30; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2352)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x70; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2160)) *)
  0x49; 0x8d; 0x94; 0x24; 0xd0; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2256)) *)
  0xe8; 0xe2; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7650)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x60; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2400)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2304)) *)
  0x49; 0x8d; 0x94; 0x24; 0xd0; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2256)) *)
  0xe8; 0xc5; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7621)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xd0; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2256)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x30; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2352)) *)
  0x49; 0x8d; 0x94; 0x24; 0xa0; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2208)) *)
  0xe8; 0xa8; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7592)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xa0; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2208)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2400)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2064)) *)
  0xe8; 0x8b; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7563)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2064)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xd0; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2256)) *)
  0x49; 0x8d; 0x94; 0x24; 0xe0; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2016)) *)
  0xe8; 0x6e; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7534)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2016)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2208)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1824)) *)
  0xe8; 0x51; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7505)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1824)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x10; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2064)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1776)) *)
  0xe8; 0x34; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7476)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1776)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2016)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1872)) *)
  0xe8; 0x17; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7447)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2448)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1824)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1680)) *)
  0xe8; 0xfa; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7418)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1680)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1776)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1776)) *)
  0xe8; 0x07; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9223)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1776)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2448)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0xc0; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7360)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1584)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1680)) *)
  0xe8; 0xa2; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8354)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,2496)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,816)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,816)) *)
  0xe8; 0xb8; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9144)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,816)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,864)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,432)) *)
  0xe8; 0x39; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9273)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,432)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2496)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,816)) *)
  0xe8; 0x54; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7252)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,816)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,192)) *)
  0xe8; 0x36; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8246)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,528)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x26; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7206)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1680)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x0d; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7181)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,528)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1776)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,912)) *)
  0xe8; 0xf0; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7152)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,864)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,432)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,816)) *)
  0xe8; 0xfd; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8957)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,432)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,864)) *)
  0x49; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,192)) *)
  0xe8; 0xb6; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7094)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,864)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,816)) *)
  0x49; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,192)) *)
  0xe8; 0x99; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7065)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,192)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,672)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x7c; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7036)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,672)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1248)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x5f; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7007)) *)
  0x48; 0x8d; 0x7d; 0x00;  (* LEA (% rdi) (%% (rbp,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1200)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x46; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6982)) *)
  0x48; 0x8d; 0x7d; 0x30;  (* LEA (% rdi) (%% (rbp,48)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,768)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x31; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6961)) *)
  0x48; 0x8d; 0x7d; 0x60;  (* LEA (% rdi) (%% (rbp,96)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,480)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x18; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6936)) *)
  0x48; 0x8d; 0xbd; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,144)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,144)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x00; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6912)) *)
  0x48; 0x8d; 0xbd; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,192)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x70; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1392)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0xe4; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6884)) *)
  0x48; 0x8d; 0xbd; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1440)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0xcc; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6860)) *)
  0x48; 0x8d; 0xbd; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,288)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1296)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0xb0; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6832)) *)
  0x48; 0x8d; 0xbd; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,336)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x40; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1344)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x98; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6808)) *)
  0x48; 0x8d; 0xbd; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,384)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1104)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x7c; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6780)) *)
  0x48; 0x8d; 0xbd; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,432)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1152)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x64; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6756)) *)
  0x48; 0x8d; 0xbd; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,480)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xd0; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1488)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x48; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6728)) *)
  0x48; 0x8d; 0xbd; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,528)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x00; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1536)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x30; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6704)) *)
  0x48; 0x8d; 0xbd; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,576)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1008)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0x14; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6676)) *)
  0x48; 0x8d; 0xbd; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,624)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1056)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0xfc; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6652)) *)
  0x48; 0x8d; 0xbd; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,672)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,336)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1584)) *)
  0xe8; 0xe0; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6624)) *)
  0x48; 0x8d; 0xbd; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,720)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,384)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0xc8; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6600)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xa0; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2208)) *)
  0x49; 0x8d; 0x94; 0x24; 0x50; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1872)) *)
  0xe8; 0xaf; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6575)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,336)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2400)) *)
  0x49; 0x8d; 0x94; 0x24; 0xb0; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1968)) *)
  0xe8; 0x92; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6546)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,480)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2304)) *)
  0x49; 0x8d; 0x94; 0x24; 0x70; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2160)) *)
  0xe8; 0x75; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6517)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,816)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x40; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,2112)) *)
  0x49; 0x8d; 0x94; 0x24; 0x30; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2352)) *)
  0xe8; 0x58; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6488)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,912)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1920)) *)
  0x49; 0x8d; 0x94; 0x24; 0xd0; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2256)) *)
  0xe8; 0x3b; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6459)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1008)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1728)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x08; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2064)) *)
  0xe8; 0x1e; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6430)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1104)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,1632)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1824)) *)
  0xe8; 0x01; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6401)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,1200)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,960)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,2448)) *)
  0xe8; 0xe4; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6372)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,960)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,624)) *)
  0x49; 0x8d; 0x94; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1776)) *)
  0xe8; 0xc7; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6343)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,624)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,240)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0xe8; 0xaa; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6314)) *)
  0x49; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,240)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,528)) *)
  0x49; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,576)) *)
  0xe8; 0x8d; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6285)) *)
  0x49; 0x8d; 0xbc; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (r12,528)) *)
  0x49; 0x8d; 0xb4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,432)) *)
  0xe8; 0xb5; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8373)) *)
  0x48; 0x8d; 0xbd; 0xa0; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,2976)) *)
  0x48; 0x8d; 0xb5; 0x00; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1536)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,384)) *)
  0x4d; 0x8d; 0x84; 0x24; 0xe0; 0x07; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,2016)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,672)) *)
  0x4c; 0x8d; 0x95; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r10) (%% (rbp,672)) *)
  0x4c; 0x8d; 0x9d; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,720)) *)
  0xe8; 0x27; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 807)) *)
  0x48; 0x8d; 0xbd; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,2880)) *)
  0x48; 0x8d; 0xb5; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1632)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1056)) *)
  0x4d; 0x8d; 0x04; 0x24;  (* LEA (% r8) (%% (r12,0)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,672)) *)
  0x4c; 0x8d; 0x95; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% r10) (%% (rbp,576)) *)
  0x4c; 0x8d; 0x9d; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,624)) *)
  0xe8; 0xea; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 746)) *)
  0x48; 0x8d; 0xbd; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,2784)) *)
  0x48; 0x8d; 0xb5; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1728)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x06; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1536)) *)
  0x4d; 0x8d; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,336)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,672)) *)
  0x4c; 0x8d; 0x95; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% r10) (%% (rbp,480)) *)
  0x4c; 0x8d; 0x9d; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,528)) *)
  0xe8; 0xa9; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 681)) *)
  0x48; 0x8d; 0xbd; 0x80; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,2688)) *)
  0x48; 0x8d; 0xb5; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1824)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1152)) *)
  0x4d; 0x8d; 0x84; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,480)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,672)) *)
  0x4c; 0x8d; 0x95; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% r10) (%% (rbp,384)) *)
  0x4c; 0x8d; 0x9d; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,432)) *)
  0xe8; 0x68; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 616)) *)
  0x48; 0x8d; 0xbd; 0x20; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,2592)) *)
  0x48; 0x8d; 0xb5; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1920)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x40; 0x05; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1344)) *)
  0x4d; 0x8d; 0x84; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,816)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,672)) *)
  0x4c; 0x8d; 0x95; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% r10) (%% (rbp,288)) *)
  0x4c; 0x8d; 0x9d; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,336)) *)
  0xe8; 0x27; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 551)) *)
  0x48; 0x8d; 0xbd; 0xc0; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,2496)) *)
  0x48; 0x8d; 0xb5; 0xe0; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2016)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0xa0; 0x05; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1440)) *)
  0x4d; 0x8d; 0x84; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,912)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,672)) *)
  0x4c; 0x8d; 0x95; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% r10) (%% (rbp,192)) *)
  0x4c; 0x8d; 0x9d; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,240)) *)
  0xe8; 0xe6; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 486)) *)
  0x48; 0x8d; 0xbd; 0x60; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,2400)) *)
  0x48; 0x8d; 0xb5; 0x40; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2112)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,144)) *)
  0x4d; 0x8d; 0x84; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,1008)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,672)) *)
  0x4c; 0x8d; 0x55; 0x60;  (* LEA (% r10) (%% (rbp,96)) *)
  0x4c; 0x8d; 0x9d; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,144)) *)
  0xe8; 0xa8; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 424)) *)
  0x48; 0x8d; 0xbd; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,2304)) *)
  0x48; 0x8d; 0xb5; 0xa0; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2208)) *)
  0x49; 0x8d; 0x94; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,528)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,768)) *)
  0x4d; 0x8d; 0x84; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,1104)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,672)) *)
  0x4c; 0x8d; 0x55; 0x00;  (* LEA (% r10) (%% (rbp,0)) *)
  0x4c; 0x8d; 0x5d; 0x30;  (* LEA (% r11) (%% (rbp,48)) *)
  0xe8; 0x6d; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 365)) *)
  0x48; 0x8d; 0xbd; 0xa0; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,1440)) *)
  0x48; 0x8d; 0xb5; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,768)) *)
  0x49; 0x8d; 0x94; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,864)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x40; 0x05; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1344)) *)
  0x4d; 0x8d; 0x84; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,1200)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,192)) *)
  0x4c; 0x8d; 0x95; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% r10) (%% (rbp,288)) *)
  0x4c; 0x8d; 0x9d; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,336)) *)
  0xe8; 0x2c; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 300)) *)
  0x48; 0x8d; 0xbd; 0x40; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,1344)) *)
  0x48; 0x8d; 0xb5; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,864)) *)
  0x49; 0x8d; 0x94; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,864)) *)
  0x49; 0x8d; 0x8c; 0x24; 0xa0; 0x05; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,1440)) *)
  0x4d; 0x8d; 0x84; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,960)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,192)) *)
  0x4c; 0x8d; 0x95; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% r10) (%% (rbp,192)) *)
  0x4c; 0x8d; 0x9d; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,240)) *)
  0xe8; 0xeb; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 235)) *)
  0x48; 0x8d; 0xbd; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,1248)) *)
  0x48; 0x8d; 0xb5; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,960)) *)
  0x49; 0x8d; 0x94; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,864)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,144)) *)
  0x4d; 0x8d; 0x84; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,624)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,192)) *)
  0x4c; 0x8d; 0x55; 0x60;  (* LEA (% r10) (%% (rbp,96)) *)
  0x4c; 0x8d; 0x9d; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% r11) (%% (rbp,144)) *)
  0xe8; 0xad; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 173)) *)
  0x48; 0x8d; 0xbd; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbp,1152)) *)
  0x48; 0x8d; 0xb5; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1056)) *)
  0x49; 0x8d; 0x94; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,864)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,768)) *)
  0x4d; 0x8d; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% r8) (%% (r12,240)) *)
  0x4d; 0x8d; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% r9) (%% (r12,192)) *)
  0x4c; 0x8d; 0x55; 0x00;  (* LEA (% r10) (%% (rbp,0)) *)
  0x4c; 0x8d; 0x5d; 0x30;  (* LEA (% r11) (%% (rbp,48)) *)
  0xe8; 0x72; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 114)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (r12,48)) *)
  0x49; 0x8d; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,288)) *)
  0xe8; 0x6c; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5484)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (r12,48)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x94; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,720)) *)
  0xe8; 0x56; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5462)) *)
  0x49; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (r12,0)) *)
  0x49; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (r12,48)) *)
  0x49; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (r12,96)) *)
  0xe8; 0x43; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5443)) *)
  0x49; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (r12,48)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,1680)) *)
  0xe8; 0x2d; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5421)) *)
  0x49; 0x8d; 0x7d; 0x00;  (* LEA (% rdi) (%% (r13,0)) *)
  0x49; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (r12,48)) *)
  0x48; 0x8d; 0x53; 0x60;  (* LEA (% rdx) (%% (rbx,96)) *)
  0xe8; 0x1b; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5403)) *)
  0x48; 0x83; 0xc4; 0x08;  (* ADD (% rsp) (Imm8 (word 8)) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xd8; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 216)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x49; 0x89; 0xcd;        (* MOV (% r13) (% rcx) *)
  0x4d; 0x89; 0xc6;        (* MOV (% r14) (% r8) *)
  0x4d; 0x89; 0xcf;        (* MOV (% r15) (% r9) *)
  0x4c; 0x89; 0x14; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r11) *)
  0x48; 0x8d; 0x7c; 0x24; 0x10;
                           (* LEA (% rdi) (%% (rsp,16)) *)
  0x49; 0x8d; 0x37;        (* LEA (% rsi) (%% (r15,0)) *)
  0x48; 0x8b; 0x14; 0x24;  (* MOV (% rdx) (Memop Quadword (%% (rsp,0))) *)
  0xe8; 0xfd; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7165)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (r13,0)) *)
  0xe8; 0x89; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7305)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x70;
                           (* LEA (% rdi) (%% (rsp,112)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0x49; 0x8d; 0x16;        (* LEA (% rdx) (%% (r14,0)) *)
  0xe8; 0xaf; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5295)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x70;
                           (* LEA (% rsi) (%% (rsp,112)) *)
  0xe8; 0x97; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6295)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x54; 0x24; 0x10;
                           (* LEA (% rdx) (%% (rsp,16)) *)
  0xe8; 0x56; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7254)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8b; 0x34; 0x24;  (* MOV (% rsi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8d; 0x13;        (* LEA (% rdx) (%% (rbx,0)) *)
  0xe8; 0x45; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7237)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x74; 0x24; 0x70;
                           (* LEA (% rsi) (%% (rsp,112)) *)
  0x48; 0x8d; 0x54; 0x24; 0x70;
                           (* LEA (% rdx) (%% (rsp,112)) *)
  0xe8; 0x90; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7056)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x70;
                           (* LEA (% rdi) (%% (rsp,112)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0xe8; 0x4f; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5199)) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0x48; 0x8d; 0x74; 0x24; 0x70;
                           (* LEA (% rsi) (%% (rsp,112)) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0xe8; 0x04; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7172)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (r13,0)) *)
  0xe8; 0x54; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6996)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x70;
                           (* LEA (% rdi) (%% (rsp,112)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0x49; 0x8d; 0x16;        (* LEA (% rdx) (%% (r14,0)) *)
  0xe8; 0x18; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5144)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x70;
                           (* LEA (% rsi) (%% (rsp,112)) *)
  0xe8; 0x00; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6144)) *)
  0x48; 0x8d; 0x7d; 0x00;  (* LEA (% rdi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x54; 0x24; 0x10;
                           (* LEA (% rdx) (%% (rsp,16)) *)
  0xe8; 0xbe; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7102)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x10;
                           (* LEA (% rdi) (%% (rsp,16)) *)
  0x48; 0x8b; 0x34; 0x24;  (* MOV (% rsi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (rbp,0)) *)
  0xe8; 0xac; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7084)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x70;
                           (* LEA (% rsi) (%% (rsp,112)) *)
  0x48; 0x8d; 0x54; 0x24; 0x70;
                           (* LEA (% rdx) (%% (rsp,112)) *)
  0xe8; 0xfa; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6906)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x70;
                           (* LEA (% rdi) (%% (rsp,112)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x54; 0x24; 0x10;
                           (* LEA (% rdx) (%% (rsp,16)) *)
  0xe8; 0xbc; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 5052)) *)
  0x48; 0x8d; 0x7d; 0x30;  (* LEA (% rdi) (%% (rbp,48)) *)
  0x48; 0x8d; 0x74; 0x24; 0x70;
                           (* LEA (% rsi) (%% (rsp,112)) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0xe8; 0xd3; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6867)) *)
  0x48; 0x81; 0xc4; 0xd8; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 216)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x48; 0x83; 0xec; 0x08;  (* SUB (% rsp) (Imm8 (word 8)) *)
  0xe8; 0x58; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 88)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0x81; 0xc7; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rdi) (Imm32 (word 512)) *)
  0xe8; 0x48; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 72)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0x81; 0xc7; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rdi) (Imm32 (word 512)) *)
  0xe8; 0x38; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 56)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0x81; 0xc7; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rdi) (Imm32 (word 512)) *)
  0xe8; 0x28; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 40)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0x81; 0xc7; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rdi) (Imm32 (word 512)) *)
  0xe8; 0x18; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 24)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0x81; 0xc7; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rdi) (Imm32 (word 512)) *)
  0xe8; 0x08; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 8)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x48; 0x83; 0xc4; 0x08;  (* ADD (% rsp) (Imm8 (word 8)) *)
  0xc3;                    (* RET *)
  0x48; 0x81; 0xec; 0x08; 0x02; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 520)) *)
  0x48; 0xb8; 0x00; 0x04; 0x08; 0x0c; 0x01; 0x05; 0x09; 0x0d;
                           (* MOV (% rax) (Imm64 (word 939287499338417152)) *)
  0xc4; 0x61; 0xf9; 0x6e; 0xf8;
                           (* VMOVQ (%_% xmm15) (% rax) *)
  0x48; 0xb8; 0x02; 0x06; 0x0a; 0x0e; 0x03; 0x07; 0x0b; 0x0f;
                           (* MOV (% rax) (Imm64 (word 1083967845014570498)) *)
  0xc4; 0x63; 0x81; 0x22; 0xf8; 0x01;
                           (* VPINSRQ (%_% xmm15) (%_% xmm15) (% rax) (Imm8 (word 1)) *)
  0xc4; 0x43; 0x05; 0x38; 0xff; 0x01;
                           (* VINSERTI128 (%_% ymm15) (%_% ymm15) (%_% xmm15) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x06;  (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,0))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0x86; 0x00; 0x06; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (Memop Word128 (%% (rsi,1536)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x60;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,96))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x60; 0x06; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,1632)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,192))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0xc0; 0x06; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,1728)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,288))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0x20; 0x07; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,1824)))
(Imm8 (word 1)) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc7;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x04; 0x24;
                           (* VMOVDQU (Memop Word256 (%% (rsp,0))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x4c; 0x24; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rsp,32))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x54; 0x24; 0x40;
                           (* VMOVDQU (Memop Word256 (%% (rsp,64))) (%_% ymm2) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdf;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x5c; 0x24; 0x60;
                           (* VMOVDQU (Memop Word256 (%% (rsp,96))) (%_% ymm3) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,384))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0x86; 0x80; 0x07; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (Memop Word128 (%% (rsi,1920)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,480))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0xe0; 0x07; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,2016)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,576))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0x40; 0x08; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,2112)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,672))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0xa0; 0x08; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,2208)))
(Imm8 (word 1)) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc7;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,128))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,160))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,192))) (%_% ymm2) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdf;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,224))) (%_% ymm3) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,768))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0x86; 0x00; 0x09; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (Memop Word128 (%% (rsi,2304)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,864))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x60; 0x09; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,2400)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,960))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0xc0; 0x09; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,2496)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0x20; 0x04; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,1056))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0x20; 0x0a; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,2592)))
(Imm8 (word 1)) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc7;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,256))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,288))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,320))) (%_% ymm2) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdf;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,352))) (%_% ymm3) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x80; 0x04; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,1152))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0x86; 0x80; 0x0a; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (Memop Word128 (%% (rsi,2688)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xe0; 0x04; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,1248))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0xe0; 0x0a; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,2784)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0x40; 0x05; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,1344))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0x40; 0x0b; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,2880)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0xa0; 0x05; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,1440))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0xa0; 0x0b; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,2976)))
(Imm8 (word 1)) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc7;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,384))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,416))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,448))) (%_% ymm2) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdf;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,480))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x04; 0x24;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,0))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,128))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,256))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,384))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfe; 0x7f; 0x07;  (* VMOVDQU (Memop Word256 (%% (rdi,0))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x4f; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rdi,32))) (%_% ymm1) *)
  0xc5; 0xfe; 0x7f; 0x57; 0x40;
                           (* VMOVDQU (Memop Word256 (%% (rdi,64))) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x5f; 0x60;
                           (* VMOVDQU (Memop Word256 (%% (rdi,96))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x44; 0x24; 0x20;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,32))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,160))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,288))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,416))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfe; 0x7f; 0x87; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,128))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x8f; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,160))) (%_% ymm1) *)
  0xc5; 0xfe; 0x7f; 0x97; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,192))) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9f; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,224))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x44; 0x24; 0x40;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,64))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,192))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,320))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,448))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfe; 0x7f; 0x87; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,256))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x8f; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,288))) (%_% ymm1) *)
  0xc5; 0xfe; 0x7f; 0x97; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,320))) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9f; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,352))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x44; 0x24; 0x60;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,96))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,224))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,352))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,480))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfe; 0x7f; 0x87; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,384))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x8f; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,416))) (%_% ymm1) *)
  0xc5; 0xfe; 0x7f; 0x97; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,448))) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9f; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,480))) (%_% ymm3) *)
  0x48; 0x81; 0xc4; 0x08; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 520)) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x48; 0x81; 0xec; 0x08; 0x02; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 520)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0xb8; 0x1f; 0x1f; 0x1f; 0x1f;
                           (* MOV (% eax) (Imm32 (word 522133279)) *)
  0xc5; 0x79; 0x6e; 0xd0;  (* VMOVD (%_% xmm10) (% eax) *)
  0xc4; 0x42; 0x7d; 0x58; 0xd2;
                           (* VPBROADCASTD (%_% ymm10) (%_% xmm10) *)
  0xb8; 0x10; 0x10; 0x10; 0x10;
                           (* MOV (% eax) (Imm32 (word 269488144)) *)
  0xc5; 0x79; 0x6e; 0xd8;  (* VMOVD (%_% xmm11) (% eax) *)
  0xc4; 0x42; 0x79; 0x58; 0xdb;
                           (* VPBROADCASTD (%_% xmm11) (%_% xmm11) *)
  0xc4; 0x41; 0x19; 0xef; 0xe4;
                           (* VPXOR (%_% xmm12) (%_% xmm12) (%_% xmm12) *)
  0xc4; 0x43; 0x1d; 0x38; 0xdb; 0x01;
                           (* VINSERTI128 (%_% ymm11) (%_% ymm12) (%_% xmm11) (Imm8 (word 1)) *)
  0xb8; 0x70; 0x70; 0x70; 0x70;
                           (* MOV (% eax) (Imm32 (word 1886417008)) *)
  0xc5; 0x79; 0x6e; 0xe0;  (* VMOVD (%_% xmm12) (% eax) *)
  0xc4; 0x42; 0x7d; 0x58; 0xe4;
                           (* VPBROADCASTD (%_% ymm12) (%_% xmm12) *)
  0xc5; 0x7a; 0x6f; 0x02;  (* VMOVDQU (%_% xmm8) (Memop Word128 (%% (rdx,0))) *)
  0xc4; 0x43; 0x3d; 0x38; 0xc0; 0x01;
                           (* VINSERTI128 (%_% ymm8) (%_% ymm8) (%_% xmm8) (Imm8 (word 1)) *)
  0xc4; 0x41; 0x3d; 0xdb; 0xc2;
                           (* VPAND (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x41; 0x3d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm8) (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x41; 0x3d; 0xfc; 0xc4;
                           (* VPADDB (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc5; 0x7a; 0x6f; 0x4a; 0x10;
                           (* VMOVDQU (%_% xmm9) (Memop Word128 (%% (rdx,16))) *)
  0xc4; 0x43; 0x35; 0x38; 0xc9; 0x01;
                           (* VINSERTI128 (%_% ymm9) (%_% ymm9) (%_% xmm9) (Imm8 (word 1)) *)
  0xc4; 0x41; 0x35; 0xdb; 0xca;
                           (* VPAND (%_% ymm9) (%_% ymm9) (%_% ymm10) *)
  0xc4; 0x41; 0x35; 0xef; 0xcb;
                           (* VPXOR (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x41; 0x35; 0xfc; 0xcc;
                           (* VPADDB (%_% ymm9) (%_% ymm9) (%_% ymm12) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0xe8; 0x9f; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 159)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0xe8; 0x1b; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 795)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0xb5; 0x00; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,512)) *)
  0xe8; 0x85; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 133)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x7b; 0x10;  (* LEA (% rdi) (%% (rbx,16)) *)
  0xe8; 0x00; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 768)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0xb5; 0x00; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1024)) *)
  0xe8; 0x6a; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 106)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x7b; 0x20;  (* LEA (% rdi) (%% (rbx,32)) *)
  0xe8; 0xe5; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 741)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0xb5; 0x00; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1536)) *)
  0xe8; 0x4f; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 79)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0xe8; 0xca; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 714)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0xb5; 0x00; 0x08; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2048)) *)
  0xe8; 0x34; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 52)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x7b; 0x40;  (* LEA (% rdi) (%% (rbx,64)) *)
  0xe8; 0xaf; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 687)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0xb5; 0x00; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2560)) *)
  0xe8; 0x19; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 25)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x7b; 0x50;  (* LEA (% rdi) (%% (rbx,80)) *)
  0xe8; 0x94; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 660)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x48; 0x81; 0xc4; 0x08; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 520)) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0xc5; 0xfe; 0x6f; 0x06;  (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,0))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x17;  (* VMOVDQU (Memop Word256 (%% (rdi,0))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x46; 0x20;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,32))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x57; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rdi,32))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x46; 0x40;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,64))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x57; 0x40;
                           (* VMOVDQU (Memop Word256 (%% (rdi,64))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x46; 0x60;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,96))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x57; 0x60;
                           (* VMOVDQU (Memop Word256 (%% (rdi,96))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,128))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,128))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,160))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,160))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,192))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,192))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,224))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,224))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,256))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,256))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,288))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,288))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,320))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,320))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,352))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,352))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,384))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,384))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,416))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,416))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,448))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,448))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,480))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc1;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm9) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd0; 0x20;
                           (* VPERM2I128 (%_% ymm2) (%_% ymm1) (%_% ymm0) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xd8; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm0) (Imm8 (word 49)) *)
  0xc5; 0xed; 0xef; 0xd3;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x97; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rdi,480))) (%_% ymm2) *)
  0xc3;                    (* RET *)
  0x48; 0x81; 0xec; 0x08; 0x02; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 520)) *)
  0x48; 0xb8; 0x00; 0x04; 0x08; 0x0c; 0x01; 0x05; 0x09; 0x0d;
                           (* MOV (% rax) (Imm64 (word 939287499338417152)) *)
  0xc4; 0x61; 0xf9; 0x6e; 0xf8;
                           (* VMOVQ (%_% xmm15) (% rax) *)
  0x48; 0xb8; 0x02; 0x06; 0x0a; 0x0e; 0x03; 0x07; 0x0b; 0x0f;
                           (* MOV (% rax) (Imm64 (word 1083967845014570498)) *)
  0xc4; 0x63; 0x81; 0x22; 0xf8; 0x01;
                           (* VPINSRQ (%_% xmm15) (%_% xmm15) (% rax) (Imm8 (word 1)) *)
  0xc4; 0x43; 0x05; 0x38; 0xff; 0x01;
                           (* VINSERTI128 (%_% ymm15) (%_% ymm15) (%_% xmm15) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x06;  (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,0))) *)
  0xc5; 0xfe; 0x6f; 0x4e; 0x20;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,32))) *)
  0xc5; 0xfe; 0x6f; 0x56; 0x40;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsi,64))) *)
  0xc5; 0xfe; 0x6f; 0x5e; 0x60;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsi,96))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc7;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x04; 0x24;
                           (* VMOVDQU (Memop Word256 (%% (rsp,0))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x4c; 0x24; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rsp,32))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x54; 0x24; 0x40;
                           (* VMOVDQU (Memop Word256 (%% (rsp,64))) (%_% ymm2) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdf;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x5c; 0x24; 0x60;
                           (* VMOVDQU (Memop Word256 (%% (rsp,96))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,128))) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,160))) *)
  0xc5; 0xfe; 0x6f; 0x96; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsi,192))) *)
  0xc5; 0xfe; 0x6f; 0x9e; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsi,224))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc7;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,128))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,160))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,192))) (%_% ymm2) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdf;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,224))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,256))) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,288))) *)
  0xc5; 0xfe; 0x6f; 0x96; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsi,320))) *)
  0xc5; 0xfe; 0x6f; 0x9e; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsi,352))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc7;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,256))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,288))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,320))) (%_% ymm2) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdf;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,352))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,384))) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,416))) *)
  0xc5; 0xfe; 0x6f; 0x96; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsi,448))) *)
  0xc5; 0xfe; 0x6f; 0x9e; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsi,480))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc7;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,384))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,416))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,448))) (%_% ymm2) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdf;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,480))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x04; 0x24;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,0))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,128))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,256))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,384))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfa; 0x7f; 0x07;  (* VMOVDQU (Memop Word128 (%% (rdi,0))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x00; 0x06; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1536))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x4f; 0x60;
                           (* VMOVDQU (Memop Word128 (%% (rdi,96))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x60; 0x06; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1632))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,192))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xc0; 0x06; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1728))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,288))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x20; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1824))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x44; 0x24; 0x20;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,32))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,160))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,288))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,416))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,384))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x80; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1920))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,480))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0xe0; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2016))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,576))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x40; 0x08; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2112))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,672))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xa0; 0x08; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2208))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x44; 0x24; 0x40;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,64))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,192))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,320))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,448))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,768))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x00; 0x09; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2304))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,864))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x60; 0x09; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2400))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,960))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xc0; 0x09; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2496))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x20; 0x04; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1056))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x20; 0x0a; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2592))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x44; 0x24; 0x60;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,96))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,224))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,352))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,480))) *)
  0xc5; 0xfd; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm1) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x7d; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm0) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm5) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm3) (Imm8 (word 177)) *)
  0xc5; 0xfd; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm5) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% ymm4) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xfd; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% ymm2) (%_% ymm0) (%_% ymm2) *)
  0xc5; 0xf5; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xf5; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfd; 0x6f; 0xc4;  (* VMOVDQA (%_% ymm0) (%_% ymm4) *)
  0xc5; 0xfd; 0x6f; 0xcd;  (* VMOVDQA (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x80; 0x04; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1152))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x80; 0x0a; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2688))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xe0; 0x04; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1248))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0xe0; 0x0a; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2784))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x40; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1344))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x40; 0x0b; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2880))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xa0; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1440))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xa0; 0x0b; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2976))) (%_% ymm3) (Imm8 (word 1)) *)
  0x48; 0x81; 0xc4; 0x08; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 520)) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x81; 0xec; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 192)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x8b; 0x45; 0x00;  (* MOV (% rax) (Memop Quadword (%% (rbp,0))) *)
  0x48; 0x89; 0x03;        (* MOV (Memop Quadword (%% (rbx,0))) (% rax) *)
  0x48; 0x8b; 0x45; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rbp,8))) *)
  0x48; 0x89; 0x43; 0x08;  (* MOV (Memop Quadword (%% (rbx,8))) (% rax) *)
  0x48; 0x8b; 0x45; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rbp,16))) *)
  0x48; 0x89; 0x43; 0x10;  (* MOV (Memop Quadword (%% (rbx,16))) (% rax) *)
  0x48; 0x8b; 0x45; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rbp,24))) *)
  0x48; 0x89; 0x43; 0x18;  (* MOV (Memop Quadword (%% (rbx,24))) (% rax) *)
  0x48; 0x8b; 0x45; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rbp,32))) *)
  0x48; 0x89; 0x43; 0x20;  (* MOV (Memop Quadword (%% (rbx,32))) (% rax) *)
  0x48; 0x8b; 0x45; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rbp,40))) *)
  0x48; 0x89; 0x43; 0x28;  (* MOV (Memop Quadword (%% (rbx,40))) (% rax) *)
  0x48; 0x8b; 0x45; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rbp,48))) *)
  0x48; 0x89; 0x43; 0x30;  (* MOV (Memop Quadword (%% (rbx,48))) (% rax) *)
  0x48; 0x8b; 0x45; 0x38;  (* MOV (% rax) (Memop Quadword (%% (rbp,56))) *)
  0x48; 0x89; 0x43; 0x38;  (* MOV (Memop Quadword (%% (rbx,56))) (% rax) *)
  0x48; 0x8b; 0x45; 0x40;  (* MOV (% rax) (Memop Quadword (%% (rbp,64))) *)
  0x48; 0x89; 0x43; 0x40;  (* MOV (Memop Quadword (%% (rbx,64))) (% rax) *)
  0x48; 0x8b; 0x45; 0x48;  (* MOV (% rax) (Memop Quadword (%% (rbp,72))) *)
  0x48; 0x89; 0x43; 0x48;  (* MOV (Memop Quadword (%% (rbx,72))) (% rax) *)
  0x48; 0x8b; 0x45; 0x50;  (* MOV (% rax) (Memop Quadword (%% (rbp,80))) *)
  0x48; 0x89; 0x43; 0x50;  (* MOV (Memop Quadword (%% (rbx,80))) (% rax) *)
  0x48; 0x8b; 0x45; 0x58;  (* MOV (% rax) (Memop Quadword (%% (rbp,88))) *)
  0x48; 0x89; 0x43; 0x58;  (* MOV (Memop Quadword (%% (rbx,88))) (% rax) *)
  0x48; 0xc7; 0x43; 0x60; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbx,96))) (Imm32 (word 1)) *)
  0x48; 0xc7; 0x43; 0x68; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbx,104))) (Imm32 (word 0)) *)
  0x48; 0xc7; 0x43; 0x70; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbx,112))) (Imm32 (word 0)) *)
  0x48; 0xc7; 0x43; 0x78; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbx,120))) (Imm32 (word 0)) *)
  0x48; 0xc7; 0x83; 0x80; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbx,128))) (Imm32 (word 0)) *)
  0x48; 0xc7; 0x83; 0x88; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbx,136))) (Imm32 (word 0)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0xe8; 0x62; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2146)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x22; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3106)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x73; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2931)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x36; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1078)) *)
  0x48; 0x8d; 0xbb; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x56; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3414)) *)
  0x48; 0x8d; 0xbb; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x73; 0x30;  (* LEA (% rsi) (%% (rbx,48)) *)
  0xe8; 0x75; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10101)) *)
  0x48; 0x81; 0xc4; 0xc0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 192)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x48; 0x83; 0xec; 0x08;  (* SUB (% rsp) (Imm8 (word 8)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x49; 0x89; 0xcd;        (* MOV (% r13) (% rcx) *)
  0x49; 0x83; 0xed; 0x01;  (* SUB (% r13) (Imm8 (word 1)) *)
  0x43; 0x0f; 0xb6; 0x04; 0x2c;
                           (* MOVZX (% eax) (Memop Byte (%%% (r12,0,r13))) *)
  0xc1; 0xe8; 0x07;        (* SHR (% eax) (Imm8 (word 7)) *)
  0x44; 0x89; 0xea;        (* MOV (% edx) (% r13d) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0x31; 0xc2;              (* XOR (% edx) (% eax) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x4b; 0x8d; 0x74; 0x6d; 0x00;
                           (* LEA (% rsi) (%%% (r13,1,r13)) *)
  0x48; 0xc1; 0xe6; 0x05;  (* SHL (% rsi) (Imm8 (word 5)) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x10; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 16)) *)
  0x4d; 0x85; 0xed;        (* TEST (% r13) (% r13) *)
  0x75; 0xd0;              (* JNE (Imm8 (word 208)) *)
  0x48; 0x83; 0xc4; 0x08;  (* ADD (% rsp) (Imm8 (word 8)) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x83; 0xec; 0x30;  (* SUB (% rsp) (Imm8 (word 48)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x4f; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 79)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x47; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 71)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x3f; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 63)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x37; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 55)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x2f; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 47)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0xc5; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 197)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x4c; 0x89; 0xe6;        (* MOV (% rsi) (% r12) *)
  0x48; 0x8d; 0x55; 0x30;  (* LEA (% rdx) (%% (rbp,48)) *)
  0xe8; 0x87; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3463)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x48; 0x89; 0xe2;        (* MOV (% rdx) (% rsp) *)
  0xe8; 0x19; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 281)) *)
  0x48; 0x83; 0xc4; 0x30;  (* ADD (% rsp) (Imm8 (word 48)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x83; 0xec; 0x60;  (* SUB (% rsp) (Imm8 (word 96)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x93; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,192)) *)
  0xe8; 0x36; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 822)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0xb3; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0xcc; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8908)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0xb8; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10680)) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x53; 0x30;  (* LEA (% rdx) (%% (rbx,48)) *)
  0xe8; 0x01; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 769)) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0x48; 0x8d; 0xb3; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x93; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,144)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x30;
                           (* LEA (% rcx) (%% (rsp,48)) *)
  0xe8; 0xca; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7114)) *)
  0x48; 0x8d; 0xbb; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,144)) *)
  0x48; 0x8d; 0xb3; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x53; 0x30;  (* LEA (% rdx) (%% (rbx,48)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x30;
                           (* LEA (% rcx) (%% (rsp,48)) *)
  0xe8; 0xfb; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5371)) *)
  0x48; 0x8d; 0xbb; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x73; 0x30;  (* LEA (% rsi) (%% (rbx,48)) *)
  0xe8; 0x18; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9752)) *)
  0x48; 0x83; 0xc4; 0x60;  (* ADD (% rsp) (Imm8 (word 96)) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x83; 0xec; 0x60;  (* SUB (% rsp) (Imm8 (word 96)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x93; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,192)) *)
  0xe8; 0x98; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 664)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0xb3; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x2e; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8750)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x1a; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10522)) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x53; 0x30;  (* LEA (% rdx) (%% (rbx,48)) *)
  0xe8; 0x63; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 611)) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0x48; 0x8d; 0xb3; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x93; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,144)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x30;
                           (* LEA (% rcx) (%% (rsp,48)) *)
  0xe8; 0x2c; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6956)) *)
  0x48; 0x83; 0xc4; 0x60;  (* ADD (% rsp) (Imm8 (word 96)) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x81; 0xec; 0x50; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 336)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0xe8; 0x17; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1559)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x0e; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 526)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x13;        (* LEA (% rdx) (%% (rbx,0)) *)
  0xe8; 0xc4; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2500)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0xea; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 490)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xd3; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1491)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0xe8; 0xc6; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 454)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x53; 0x30;  (* LEA (% rdx) (%% (rbx,48)) *)
  0xe8; 0x78; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2424)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0x52; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2642)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x8a; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 394)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x74; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 372)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x5a; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1370)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0x12; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2322)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0xf9; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2297)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0xe5; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2277)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0xd1; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2257)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0xb8; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2232)) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xde; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 222)) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0x48; 0x8d; 0x4b; 0x30;  (* LEA (% rcx) (%% (rbx,48)) *)
  0x4c; 0x8d; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% r8) (%% (rsp,240)) *)
  0xe8; 0x7b; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2939)) *)
  0x48; 0x8d; 0xbb; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,144)) *)
  0x4c; 0x8d; 0x43; 0x30;  (* LEA (% r8) (%% (rbx,48)) *)
  0xe8; 0x57; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2903)) *)
  0x48; 0x8d; 0xbb; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x73; 0x30;  (* LEA (% rsi) (%% (rbx,48)) *)
  0xe8; 0xeb; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9195)) *)
  0x48; 0x81; 0xc4; 0x50; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 336)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x48; 0x83; 0xec; 0x38;  (* SUB (% rsp) (Imm8 (word 56)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x49; 0x89; 0xcd;        (* MOV (% r13) (% rcx) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x75; 0x60;  (* LEA (% rsi) (%% (rbp,96)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x59; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 89)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x75; 0x30;  (* LEA (% rsi) (%% (rbp,48)) *)
  0xe8; 0x00; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2304)) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0x4c; 0x89; 0xee;        (* MOV (% rsi) (% r13) *)
  0x48; 0xf7; 0xd6;        (* NOT (% rsi) *)
  0x48; 0x89; 0xe2;        (* MOV (% rdx) (% rsp) *)
  0xe8; 0x59; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2649)) *)
  0x48; 0x8b; 0x45; 0x00;  (* MOV (% rax) (Memop Quadword (%% (rbp,0))) *)
  0x48; 0x89; 0x03;        (* MOV (Memop Quadword (%% (rbx,0))) (% rax) *)
  0x48; 0x8b; 0x45; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rbp,8))) *)
  0x48; 0x89; 0x43; 0x08;  (* MOV (Memop Quadword (%% (rbx,8))) (% rax) *)
  0x48; 0x8b; 0x45; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rbp,16))) *)
  0x48; 0x89; 0x43; 0x10;  (* MOV (Memop Quadword (%% (rbx,16))) (% rax) *)
  0x48; 0x8b; 0x45; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rbp,24))) *)
  0x48; 0x89; 0x43; 0x18;  (* MOV (Memop Quadword (%% (rbx,24))) (% rax) *)
  0x48; 0x8b; 0x45; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rbp,32))) *)
  0x48; 0x89; 0x43; 0x20;  (* MOV (Memop Quadword (%% (rbx,32))) (% rax) *)
  0x48; 0x8b; 0x45; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rbp,40))) *)
  0x48; 0x89; 0x43; 0x28;  (* MOV (Memop Quadword (%% (rbx,40))) (% rax) *)
  0x48; 0x83; 0xc4; 0x38;  (* ADD (% rsp) (Imm8 (word 56)) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x30;  (* SUB (% rsp) (Imm8 (word 48)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADCX (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADCX (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% r13,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADCX (% r12) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% rbx) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADCX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADCX (% r8) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADCX (% r9) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x28;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADCX (% r10) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADCX (% r11) (% rbp) *)
  0x48; 0x8b; 0x51; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rcx,32))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADCX (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x28;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0x48; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xbe; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 1)) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x4c; 0x11; 0xe1;        (* ADC (% rcx) (% r12) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x4d; 0x11; 0xe0;        (* ADC (% r8) (% r12) *)
  0x4d; 0x11; 0xe9;        (* ADC (% r9) (% r13) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xed; 0x20;
                           (* SHLD (% rbp) (% r13) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x20;
                           (* SHLD (% r13) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x20;
                           (* SHLD (% r12) (% r11) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x4c; 0x19; 0xe0;        (* SBB (% rax) (% r12) *)
  0x4d; 0x19; 0xec;        (* SBB (% r12) (% r13) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xdc;        (* ADD (% r12) (% r11) *)
  0x49; 0x11; 0xf5;        (* ADC (% r13) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4d; 0x11; 0xe8;        (* ADC (% r8) (% r13) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x4c; 0x8b; 0x1c; 0x24;  (* MOV (% r11) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x64; 0x24; 0x08;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x10;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x0f; 0xa4; 0xd5; 0x20;
                           (* SHLD (% rbp) (% r10) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x20;
                           (* SHLD (% r10) (% r9) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x20;
                           (* SHLD (% r9) (% r8) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0x19; 0xea;        (* SBB (% r10) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc1;        (* ADD (% r9) (% r8) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4d; 0x11; 0xcd;        (* ADC (% r13) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x4c; 0x11; 0xf2;        (* ADC (% rdx) (% r14) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x41; 0x89; 0xc0;        (* MOV (% r8d) (% eax) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x4d; 0x31; 0xc1;        (* XOR (% r9) (% r8) *)
  0x4c; 0x8d; 0x14; 0x00;  (* LEA (% r10) (%%% (rax,0,rax)) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x48; 0x11; 0xc3;        (* ADC (% rbx) (% rax) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x11; 0xc2;        (* ADC (% rdx) (% rax) *)
  0x4c; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r11) *)
  0x4c; 0x89; 0x67; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r13) *)
  0x48; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rcx) *)
  0x48; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rdx) *)
  0x48; 0x83; 0xc4; 0x30;  (* ADD (% rsp) (Imm8 (word 48)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x30;  (* SUB (% rsp) (Imm8 (word 48)) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0x6e; 0x08;
                           (* MULX4 (% rbp,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0x8b; 0xf6; 0x7e; 0x18;
                           (* MULX4 (% r15,% r14) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x20;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% rbp) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x08;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xcc;
                           (* ADCX (% r9) (% r12) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADOX (% r10) (% r12) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADCX (% r10) (% r12) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xdc;
                           (* ADOX (% r11) (% r12) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% rbx) (% rbx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% rbp) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% rbp) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf2;
                           (* ADOX (% r14) (% rdx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x6c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rbp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% r15) (% r15) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADOX (% r15) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xea;
                           (* ADOX (% r13) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% r8) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% r8) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% r9) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x89; 0x7c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r15) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% r11) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xea;
                           (* MULX4 (% r13,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% r13) (% rax) *)
  0x48; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xbe; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 1)) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x4c; 0x11; 0xe1;        (* ADC (% rcx) (% r12) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x4d; 0x11; 0xe0;        (* ADC (% r8) (% r12) *)
  0x4d; 0x11; 0xe9;        (* ADC (% r9) (% r13) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xed; 0x20;
                           (* SHLD (% rbp) (% r13) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x20;
                           (* SHLD (% r13) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x20;
                           (* SHLD (% r12) (% r11) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x4c; 0x19; 0xe0;        (* SBB (% rax) (% r12) *)
  0x4d; 0x19; 0xec;        (* SBB (% r12) (% r13) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xdc;        (* ADD (% r12) (% r11) *)
  0x49; 0x11; 0xf5;        (* ADC (% r13) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4d; 0x11; 0xe8;        (* ADC (% r8) (% r13) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x4c; 0x8b; 0x1c; 0x24;  (* MOV (% r11) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x64; 0x24; 0x08;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x10;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x0f; 0xa4; 0xd5; 0x20;
                           (* SHLD (% rbp) (% r10) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x20;
                           (* SHLD (% r10) (% r9) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x20;
                           (* SHLD (% r9) (% r8) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0x19; 0xea;        (* SBB (% r10) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc1;        (* ADD (% r9) (% r8) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4d; 0x11; 0xcd;        (* ADC (% r13) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x4c; 0x11; 0xf2;        (* ADC (% rdx) (% r14) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x41; 0x89; 0xc0;        (* MOV (% r8d) (% eax) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x4d; 0x31; 0xc1;        (* XOR (% r9) (% r8) *)
  0x4c; 0x8d; 0x14; 0x00;  (* LEA (% r10) (%%% (rax,0,rax)) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x48; 0x11; 0xc3;        (* ADC (% rbx) (% rax) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x11; 0xc2;        (* ADC (% rdx) (% rax) *)
  0x4c; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r11) *)
  0x4c; 0x89; 0x67; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r13) *)
  0x48; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rcx) *)
  0x48; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rdx) *)
  0x48; 0x83; 0xc4; 0x30;  (* ADD (% rsp) (Imm8 (word 48)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x03; 0x02;        (* ADD (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x13; 0x4a; 0x08;  (* ADC (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x13; 0x42; 0x10;  (* ADC (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x13; 0x4a; 0x18;  (* ADC (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x8b; 0x56; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x13; 0x52; 0x20;  (* ADC (% r10) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x8b; 0x5e; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x13; 0x5a; 0x28;  (* ADC (% r11) (Memop Quadword (%% (rdx,40))) *)
  0xba; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xd2;        (* ADC (% rdx) (% rdx) *)
  0x48; 0xbe; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rsi) (Imm64 (word 18446744069414584321)) *)
  0x48; 0x01; 0xf0;        (* ADD (% rax) (% rsi) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x11; 0xf1;        (* ADC (% rcx) (% rsi) *)
  0x49; 0x83; 0xd0; 0x01;  (* ADC (% r8) (Imm8 (word 1)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd2; 0xff;  (* ADC (% rdx) (Imm8 (word 255)) *)
  0x48; 0x21; 0xf2;        (* AND (% rdx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xd6;        (* SUB (% rsi) (% rdx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf2;        (* AND (% rdx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xd0;        (* SBB (% r8) (% rdx) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x2b; 0x02;        (* SUB (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x1b; 0x4a; 0x08;  (* SBB (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x1b; 0x42; 0x10;  (* SBB (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x1b; 0x4a; 0x18;  (* SBB (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x8b; 0x56; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x1b; 0x52; 0x20;  (* SBB (% r10) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x8b; 0x5e; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x1b; 0x5a; 0x28;  (* SBB (% r11) (Memop Quadword (%% (rdx,40))) *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf2;        (* AND (% rdx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xd6;        (* SUB (% rsi) (% rdx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf2;        (* AND (% rdx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xd0;        (* SBB (% r8) (% rdx) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x0b; 0x46; 0x08;  (* OR (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x8b; 0x4e; 0x10;  (* MOV (% rcx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x0b; 0x4e; 0x18;  (* OR (% rcx) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x0b; 0x56; 0x28;  (* OR (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x48; 0x09; 0xd0;        (* OR (% rax) (% rdx) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x4d; 0x19; 0xd2;        (* SBB (% r10) (% r10) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0x4c; 0x21; 0xd0;        (* AND (% rax) (% r10) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x21; 0xd1;        (* AND (% rcx) (% r10) *)
  0x48; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967294)) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x4d; 0x89; 0xd0;        (* MOV (% r8) (% r10) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x48; 0x2b; 0x06;        (* SUB (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x1b; 0x4e; 0x08;  (* SBB (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x1b; 0x56; 0x10;  (* SBB (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x1b; 0x46; 0x18;  (* SBB (% r8) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x1b; 0x4e; 0x20;  (* SBB (% r9) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x1b; 0x56; 0x28;  (* SBB (% r10) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x48; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rdx) *)
  0x4c; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r9) *)
  0x4c; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r10) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x41; 0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r9d) (Imm32 (word 1)) *)
  0x49; 0x21; 0xc1;        (* AND (% r9) (% rax) *)
  0x49; 0xf7; 0xd9;        (* NEG (% r9) *)
  0xb9; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ecx) (Imm32 (word 4294967295)) *)
  0x4c; 0x21; 0xc9;        (* AND (% rcx) (% r9) *)
  0x48; 0x89; 0xca;        (* MOV (% rdx) (% rcx) *)
  0x4c; 0x31; 0xca;        (* XOR (% rdx) (% r9) *)
  0x4d; 0x89; 0xc8;        (* MOV (% r8) (% r9) *)
  0x4d; 0x01; 0xc0;        (* ADD (% r8) (% r8) *)
  0x4d; 0x21; 0xc8;        (* AND (% r8) (% r9) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4d; 0x89; 0xcb;        (* MOV (% r11) (% r9) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x13; 0x56; 0x08;  (* ADC (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x13; 0x46; 0x10;  (* ADC (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x13; 0x4e; 0x18;  (* ADC (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x13; 0x56; 0x20;  (* ADC (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x13; 0x5e; 0x28;  (* ADC (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% rcx) (% rdx) (Imm8 (word 1)) *)
  0x48; 0x89; 0x0f;        (* MOV (Memop Quadword (%% (rdi,0))) (% rcx) *)
  0x4c; 0x0f; 0xac; 0xc2; 0x01;
                           (* SHRD (% rdx) (% r8) (Imm8 (word 1)) *)
  0x48; 0x89; 0x57; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rdx) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x49; 0x0f; 0xac; 0xc3; 0x01;
                           (* SHRD (% r11) (% rax) (Imm8 (word 1)) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0x49; 0x89; 0xd0;        (* MOV (% r8) (% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% rdx) (% rdx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc2;
                           (* ADOX (% r8) (% rdx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% rdx) (% rdx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% r9) (% rdx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x49; 0x89; 0xd2;        (* MOV (% r10) (% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% rdx) (% rdx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADOX (% r10) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0x49; 0x89; 0xd3;        (* MOV (% r11) (% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% rdx) (% rdx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% r11) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% rdx) (% rdx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% rdx) (% rdx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xf2;
                           (* ADOX (% rsi) (% rdx) *)
  0xba; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 1)) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% rdx) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% rdx) (% rax) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xc1; 0xe1; 0x20;  (* SHL (% rcx) (Imm8 (word 32)) *)
  0x48; 0x89; 0xd0;        (* MOV (% rax) (% rdx) *)
  0x48; 0x29; 0xc8;        (* SUB (% rax) (% rcx) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xc9;        (* ADC (% r9) (% rcx) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0xf7; 0xd1;        (* NOT (% rcx) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x21; 0xca;        (* AND (% rdx) (% rcx) *)
  0x48; 0x29; 0xd0;        (* SUB (% rax) (% rdx) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x49; 0x19; 0xd1;        (* SBB (% r9) (% rdx) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x5f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rbx) *)
  0x48; 0x83; 0xde; 0x00;  (* SBB (% rsi) (Imm8 (word 0)) *)
  0x48; 0x89; 0x77; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rsi) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x02;        (* MOV (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x0b; 0x42; 0x08;  (* OR (% rax) (Memop Quadword (%% (rdx,8))) *)
  0x48; 0x8b; 0x4a; 0x10;  (* MOV (% rcx) (Memop Quadword (%% (rdx,16))) *)
  0x48; 0x0b; 0x4a; 0x18;  (* OR (% rcx) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x8b; 0x42; 0x20;  (* MOV (% r8) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x0b; 0x42; 0x28;  (* OR (% r8) (Memop Quadword (%% (rdx,40))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x4c; 0x09; 0xc0;        (* OR (% rax) (% r8) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xc6;        (* AND (% rsi) (% rax) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x48; 0x19; 0xf6;        (* SBB (% rsi) (% rsi) *)
  0x48; 0xf7; 0xd6;        (* NOT (% rsi) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0x48; 0x09; 0xf0;        (* OR (% rax) (% rsi) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x09; 0xf1;        (* OR (% rcx) (% rsi) *)
  0x49; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm32 (word 4294967294)) *)
  0x49; 0x09; 0xf0;        (* OR (% r8) (% rsi) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm32 (word 4294967295)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4d; 0x89; 0xcb;        (* MOV (% r11) (% r9) *)
  0x48; 0x2b; 0x02;        (* SUB (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x1b; 0x4a; 0x08;  (* SBB (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x1b; 0x42; 0x10;  (* SBB (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x1b; 0x4a; 0x18;  (* SBB (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x1b; 0x52; 0x20;  (* SBB (% r10) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x1b; 0x5a; 0x28;  (* SBB (% r11) (Memop Quadword (%% (rdx,40))) *)
  0x48; 0x31; 0xf0;        (* XOR (% rax) (% rsi) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x31; 0xf1;        (* XOR (% rcx) (% rsi) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x49; 0x31; 0xf0;        (* XOR (% r8) (% rsi) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x31; 0xf1;        (* XOR (% r9) (% rsi) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x49; 0x31; 0xf2;        (* XOR (% r10) (% rsi) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x49; 0x31; 0xf3;        (* XOR (% r11) (% rsi) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xb0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 176)) *)
  0x48; 0x89; 0x74; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rsi) *)
  0x48; 0x89; 0x54; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rdx) *)
  0x48; 0x89; 0xce;        (* MOV (% rsi) (% rcx) *)
  0x4c; 0x89; 0xc1;        (* MOV (% rcx) (% r8) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r8) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADCX (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADCX (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% r13,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADCX (% r12) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% rbx) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADCX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADCX (% r8) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADCX (% r9) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x4c; 0x89; 0x54; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r10) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x28;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADCX (% r10) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x4c; 0x89; 0x5c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADCX (% r11) (% rbp) *)
  0x48; 0x8b; 0x51; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rcx,32))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x4c; 0x89; 0x64; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADCX (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x28;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0x4c; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r13) *)
  0x48; 0x8b; 0x74; 0x24; 0x40;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x44; 0x24; 0x50;
                           (* ADOX (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADCX (% r9) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x4c; 0x24; 0x58;
                           (* ADOX (% r9) (Memop Quadword (%% (rsp,88))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADCX (% r10) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x54; 0x24; 0x60;
                           (* ADOX (% r10) (Memop Quadword (%% (rsp,96))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x5c; 0x24; 0x68;
                           (* ADOX (% r11) (Memop Quadword (%% (rsp,104))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% r13,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADCX (% r12) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x64; 0x24; 0x70;
                           (* ADOX (% r12) (Memop Quadword (%% (rsp,112))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% rbx) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADCX (% r13) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x6c; 0x24; 0x78;
                           (* ADOX (% r13) (Memop Quadword (%% (rsp,120))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADCX (% r8) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADOX (% r8) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADCX (% r9) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x28;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADCX (% r10) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADCX (% r11) (% rbp) *)
  0x48; 0x8b; 0x51; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rcx,32))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADCX (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x28;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0x4c; 0x03; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x13; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x13; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x13; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,168))) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x8b; 0x6c; 0x24; 0x30;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8d; 0x75; 0x01;  (* LEA (% rsi) (%% (rbp,1)) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x4c; 0x11; 0xe1;        (* ADC (% rcx) (% r12) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x4d; 0x11; 0xe0;        (* ADC (% r8) (% r12) *)
  0x4d; 0x11; 0xe9;        (* ADC (% r9) (% r13) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xed; 0x20;
                           (* SHLD (% rbp) (% r13) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x20;
                           (* SHLD (% r13) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x20;
                           (* SHLD (% r12) (% r11) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x4c; 0x19; 0xe0;        (* SBB (% rax) (% r12) *)
  0x4d; 0x19; 0xec;        (* SBB (% r12) (% r13) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xdc;        (* ADD (% r12) (% r11) *)
  0x49; 0x11; 0xf5;        (* ADC (% r13) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4d; 0x11; 0xe8;        (* ADC (% r8) (% r13) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x4c; 0x8b; 0x1c; 0x24;  (* MOV (% r11) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x64; 0x24; 0x08;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x10;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x0f; 0xa4; 0xd5; 0x20;
                           (* SHLD (% rbp) (% r10) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x20;
                           (* SHLD (% r10) (% r9) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x20;
                           (* SHLD (% r9) (% r8) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0x19; 0xea;        (* SBB (% r10) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc1;        (* ADD (% r9) (% r8) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4d; 0x11; 0xcd;        (* ADC (% r13) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x4c; 0x11; 0xf2;        (* ADC (% rdx) (% r14) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x41; 0x89; 0xc0;        (* MOV (% r8d) (% eax) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x4d; 0x31; 0xc1;        (* XOR (% r9) (% r8) *)
  0x4c; 0x8d; 0x14; 0x00;  (* LEA (% r10) (%%% (rax,0,rax)) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x48; 0x11; 0xc3;        (* ADC (% rbx) (% rax) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x11; 0xc2;        (* ADC (% rdx) (% rax) *)
  0x4c; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r11) *)
  0x4c; 0x89; 0x67; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r13) *)
  0x48; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rcx) *)
  0x48; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rdx) *)
  0x48; 0x81; 0xc4; 0xb0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 176)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xb0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 176)) *)
  0x48; 0x89; 0x74; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rsi) *)
  0x48; 0x89; 0x54; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rdx) *)
  0x48; 0x89; 0xce;        (* MOV (% rsi) (% rcx) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0x6e; 0x08;
                           (* MULX4 (% rbp,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0x8b; 0xf6; 0x7e; 0x18;
                           (* MULX4 (% r15,% r14) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x20;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% rbp) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x08;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xcc;
                           (* ADCX (% r9) (% r12) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADOX (% r10) (% r12) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADCX (% r10) (% r12) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xdc;
                           (* ADOX (% r11) (% r12) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x48; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% rbx) (% rbx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x5c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% rbp) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% rbp) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf2;
                           (* ADOX (% r14) (% rdx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x6c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rbp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% r15) (% r15) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADOX (% r15) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xea;
                           (* ADOX (% r13) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0x74; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% r8) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% r8) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% r9) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x89; 0x7c; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r15) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% r11) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0x6c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r13) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xea;
                           (* MULX4 (% r13,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% r13) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r13) *)
  0x48; 0x8b; 0x74; 0x24; 0x40;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x44; 0x24; 0x50;
                           (* ADOX (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADCX (% r9) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x4c; 0x24; 0x58;
                           (* ADOX (% r9) (Memop Quadword (%% (rsp,88))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADCX (% r10) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x54; 0x24; 0x60;
                           (* ADOX (% r10) (Memop Quadword (%% (rsp,96))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x5c; 0x24; 0x68;
                           (* ADOX (% r11) (Memop Quadword (%% (rsp,104))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% r13,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADCX (% r12) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x64; 0x24; 0x70;
                           (* ADOX (% r12) (Memop Quadword (%% (rsp,112))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% rbx) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADCX (% r13) (% rbx) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0x6c; 0x24; 0x78;
                           (* ADOX (% r13) (Memop Quadword (%% (rsp,120))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADCX (% r8) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADOX (% r8) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADCX (% r9) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x28;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADCX (% r10) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADCX (% r11) (% rbp) *)
  0x48; 0x8b; 0x51; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rcx,32))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADCX (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x28;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0x4c; 0x03; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x13; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x13; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x13; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,168))) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x8b; 0x6c; 0x24; 0x30;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8d; 0x75; 0x01;  (* LEA (% rsi) (%% (rbp,1)) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x4c; 0x11; 0xe1;        (* ADC (% rcx) (% r12) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x4d; 0x11; 0xe0;        (* ADC (% r8) (% r12) *)
  0x4d; 0x11; 0xe9;        (* ADC (% r9) (% r13) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xed; 0x20;
                           (* SHLD (% rbp) (% r13) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x20;
                           (* SHLD (% r13) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x20;
                           (* SHLD (% r12) (% r11) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x4c; 0x19; 0xe0;        (* SBB (% rax) (% r12) *)
  0x4d; 0x19; 0xec;        (* SBB (% r12) (% r13) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xdc;        (* ADD (% r12) (% r11) *)
  0x49; 0x11; 0xf5;        (* ADC (% r13) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4d; 0x11; 0xe8;        (* ADC (% r8) (% r13) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x4c; 0x8b; 0x1c; 0x24;  (* MOV (% r11) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x64; 0x24; 0x08;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x10;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x0f; 0xa4; 0xd5; 0x20;
                           (* SHLD (% rbp) (% r10) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x20;
                           (* SHLD (% r10) (% r9) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x20;
                           (* SHLD (% r9) (% r8) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0x19; 0xea;        (* SBB (% r10) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc1;        (* ADD (% r9) (% r8) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4d; 0x11; 0xcd;        (* ADC (% r13) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x4c; 0x11; 0xf2;        (* ADC (% rdx) (% r14) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x41; 0x89; 0xc0;        (* MOV (% r8d) (% eax) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x4d; 0x31; 0xc1;        (* XOR (% r9) (% r8) *)
  0x4c; 0x8d; 0x14; 0x00;  (* LEA (% r10) (%%% (rax,0,rax)) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x48; 0x11; 0xc3;        (* ADC (% rbx) (% rax) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x11; 0xc2;        (* ADC (% rdx) (% rax) *)
  0x4c; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r11) *)
  0x4c; 0x89; 0x67; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r13) *)
  0x48; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rcx) *)
  0x48; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rdx) *)
  0x48; 0x81; 0xc4; 0xb0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 176)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xb0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 176)) *)
  0x48; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdi) *)
  0x48; 0x89; 0x74; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rsi) *)
  0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r8) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADCX (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADCX (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% r13,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADCX (% r12) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% rbx) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADCX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADCX (% r8) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADCX (% r9) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x4c; 0x89; 0x54; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r10) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x28;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADCX (% r10) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x4c; 0x89; 0x5c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADCX (% r11) (% rbp) *)
  0x48; 0x8b; 0x51; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rcx,32))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x4c; 0x89; 0x64; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADCX (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x28;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0x4c; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r13) *)
  0x48; 0x8b; 0x74; 0x24; 0x40;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0x6e; 0x08;
                           (* MULX4 (% rbp,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0x8b; 0xf6; 0x7e; 0x18;
                           (* MULX4 (% r15,% r14) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x20;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% rbp) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x08;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xcc;
                           (* ADCX (% r9) (% r12) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADOX (% r10) (% r12) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADCX (% r10) (% r12) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xdc;
                           (* ADOX (% r11) (% r12) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0x48; 0x8b; 0x4c; 0x24; 0x50;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,80))) *)
  0x48; 0x03; 0x5c; 0x24; 0x58;
                           (* ADD (% rbx) (Memop Quadword (%% (rsp,88))) *)
  0x48; 0x13; 0x6c; 0x24; 0x60;
                           (* ADC (% rbp) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x13; 0x74; 0x24; 0x68;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x13; 0x7c; 0x24; 0x70;
                           (* ADC (% r15) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x78;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x13; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* ADC (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x13; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x13; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x8b; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x83; 0xd7; 0x00;  (* ADC (% rdi) (Imm8 (word 0)) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% rcx) (% rcx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADOX (% rcx) (% rax) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% rbx) (% rbx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% rbp) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% rbp) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf2;
                           (* ADOX (% r14) (% rdx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x6c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rbp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% r15) (% r15) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADOX (% r15) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xea;
                           (* ADOX (% r13) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% r8) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% r8) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% r9) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x89; 0x7c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r15) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% r11) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xea;
                           (* MULX4 (% r13,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% rdi) (% rdi) *)
  0xf3; 0x49; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% rdi) (% r13) *)
  0x49; 0x89; 0xfd;        (* MOV (% r13) (% rdi) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0xb9; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 0)) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% rax) (% rcx) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x8b; 0x7c; 0x24; 0x38;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x8b; 0x6c; 0x24; 0x30;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8d; 0x75; 0x01;  (* LEA (% rsi) (%% (rbp,1)) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x4c; 0x11; 0xe1;        (* ADC (% rcx) (% r12) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x4d; 0x11; 0xe0;        (* ADC (% r8) (% r12) *)
  0x4d; 0x11; 0xe9;        (* ADC (% r9) (% r13) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xed; 0x20;
                           (* SHLD (% rbp) (% r13) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x20;
                           (* SHLD (% r13) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x20;
                           (* SHLD (% r12) (% r11) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x4c; 0x19; 0xe0;        (* SBB (% rax) (% r12) *)
  0x4d; 0x19; 0xec;        (* SBB (% r12) (% r13) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xdc;        (* ADD (% r12) (% r11) *)
  0x49; 0x11; 0xf5;        (* ADC (% r13) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4d; 0x11; 0xe8;        (* ADC (% r8) (% r13) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x4c; 0x8b; 0x1c; 0x24;  (* MOV (% r11) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x64; 0x24; 0x08;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x10;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x0f; 0xa4; 0xd5; 0x20;
                           (* SHLD (% rbp) (% r10) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x20;
                           (* SHLD (% r10) (% r9) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x20;
                           (* SHLD (% r9) (% r8) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0x19; 0xea;        (* SBB (% r10) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc1;        (* ADD (% r9) (% r8) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4d; 0x11; 0xcd;        (* ADC (% r13) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x4c; 0x11; 0xf2;        (* ADC (% rdx) (% r14) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x41; 0x89; 0xc0;        (* MOV (% r8d) (% eax) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x4d; 0x31; 0xc1;        (* XOR (% r9) (% r8) *)
  0x4c; 0x8d; 0x14; 0x00;  (* LEA (% r10) (%%% (rax,0,rax)) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x48; 0x11; 0xc3;        (* ADC (% rbx) (% rax) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x11; 0xc2;        (* ADC (% rdx) (% rax) *)
  0x4c; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r11) *)
  0x4c; 0x89; 0x67; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r13) *)
  0x48; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rcx) *)
  0x48; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rdx) *)
  0x48; 0x81; 0xc4; 0xb0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 176)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xb0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 176)) *)
  0x48; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdi) *)
  0x48; 0x89; 0x54; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rdx) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0x6e; 0x08;
                           (* MULX4 (% rbp,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0x8b; 0xf6; 0x7e; 0x18;
                           (* MULX4 (% r15,% r14) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x20;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% rbp) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x08;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xcc;
                           (* ADCX (% r9) (% r12) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADOX (% r10) (% r12) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADCX (% r10) (% r12) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xdc;
                           (* ADOX (% r11) (% r12) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0x48; 0x8b; 0x7c; 0x24; 0x48;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x8b; 0x0f;        (* MOV (% rcx) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x03; 0x5f; 0x08;  (* ADD (% rbx) (Memop Quadword (%% (rdi,8))) *)
  0x48; 0x13; 0x6f; 0x10;  (* ADC (% rbp) (Memop Quadword (%% (rdi,16))) *)
  0x4c; 0x13; 0x77; 0x18;  (* ADC (% r14) (Memop Quadword (%% (rdi,24))) *)
  0x4c; 0x13; 0x7f; 0x20;  (* ADC (% r15) (Memop Quadword (%% (rdi,32))) *)
  0x4c; 0x13; 0x6f; 0x28;  (* ADC (% r13) (Memop Quadword (%% (rdi,40))) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0xbf; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edi) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd7; 0x00;  (* ADC (% rdi) (Imm8 (word 0)) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% rcx) (% rcx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADOX (% rcx) (% rax) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% rbx) (% rbx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% rbp) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% rbp) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf2;
                           (* ADOX (% r14) (% rdx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x6c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rbp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% r15) (% r15) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADOX (% r15) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xea;
                           (* ADOX (% r13) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% r8) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% r8) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% r9) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x89; 0x7c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r15) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% r11) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xea;
                           (* MULX4 (% r13,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% rdi) (% rdi) *)
  0xf3; 0x49; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% rdi) (% r13) *)
  0x49; 0x89; 0xfd;        (* MOV (% r13) (% rdi) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0xb9; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 0)) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% rax) (% rcx) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x8b; 0x7c; 0x24; 0x38;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x8b; 0x6c; 0x24; 0x30;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8d; 0x75; 0x01;  (* LEA (% rsi) (%% (rbp,1)) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x4c; 0x11; 0xe1;        (* ADC (% rcx) (% r12) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x4d; 0x11; 0xe0;        (* ADC (% r8) (% r12) *)
  0x4d; 0x11; 0xe9;        (* ADC (% r9) (% r13) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xed; 0x20;
                           (* SHLD (% rbp) (% r13) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x20;
                           (* SHLD (% r13) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x20;
                           (* SHLD (% r12) (% r11) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x4c; 0x19; 0xe0;        (* SBB (% rax) (% r12) *)
  0x4d; 0x19; 0xec;        (* SBB (% r12) (% r13) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xdc;        (* ADD (% r12) (% r11) *)
  0x49; 0x11; 0xf5;        (* ADC (% r13) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4d; 0x11; 0xe8;        (* ADC (% r8) (% r13) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x4c; 0x8b; 0x1c; 0x24;  (* MOV (% r11) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x64; 0x24; 0x08;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x10;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x0f; 0xa4; 0xd5; 0x20;
                           (* SHLD (% rbp) (% r10) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x20;
                           (* SHLD (% r10) (% r9) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x20;
                           (* SHLD (% r9) (% r8) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0x19; 0xea;        (* SBB (% r10) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc1;        (* ADD (% r9) (% r8) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4d; 0x11; 0xcd;        (* ADC (% r13) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x4c; 0x11; 0xf2;        (* ADC (% rdx) (% r14) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x41; 0x89; 0xc0;        (* MOV (% r8d) (% eax) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x4d; 0x31; 0xc1;        (* XOR (% r9) (% r8) *)
  0x4c; 0x8d; 0x14; 0x00;  (* LEA (% r10) (%%% (rax,0,rax)) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x48; 0x11; 0xc3;        (* ADC (% rbx) (% rax) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x11; 0xc2;        (* ADC (% rdx) (% rax) *)
  0x4c; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r11) *)
  0x4c; 0x89; 0x67; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r13) *)
  0x48; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rcx) *)
  0x48; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rdx) *)
  0x48; 0x81; 0xc4; 0xb0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 176)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x38;  (* SUB (% rsp) (Imm8 (word 56)) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0x6e; 0x08;
                           (* MULX4 (% rbp,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0x8b; 0xf6; 0x7e; 0x18;
                           (* MULX4 (% r15,% r14) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x20;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% rbp) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x08;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xcc;
                           (* ADCX (% r9) (% r12) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADOX (% r10) (% r12) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADCX (% r10) (% r12) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xdc;
                           (* ADOX (% r11) (% r12) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% rbx) (% rbx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% rbp) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% rbp) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf2;
                           (* ADOX (% r14) (% rdx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x6c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rbp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% r15) (% r15) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADOX (% r15) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xea;
                           (* ADOX (% r13) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% r8) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% r8) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% r9) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x89; 0x7c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r15) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% r11) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xea;
                           (* MULX4 (% r13,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% r13) (% rax) *)
  0x48; 0xc7; 0x44; 0x24; 0x30; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,48))) (Imm32 (word 0)) *)
  0x48; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x8b; 0x6c; 0x24; 0x30;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8d; 0x75; 0x01;  (* LEA (% rsi) (%% (rbp,1)) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x4c; 0x11; 0xe1;        (* ADC (% rcx) (% r12) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x4d; 0x11; 0xe0;        (* ADC (% r8) (% r12) *)
  0x4d; 0x11; 0xe9;        (* ADC (% r9) (% r13) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xed; 0x20;
                           (* SHLD (% rbp) (% r13) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x20;
                           (* SHLD (% r13) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x20;
                           (* SHLD (% r12) (% r11) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x4c; 0x19; 0xe0;        (* SBB (% rax) (% r12) *)
  0x4d; 0x19; 0xec;        (* SBB (% r12) (% r13) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xdc;        (* ADD (% r12) (% r11) *)
  0x49; 0x11; 0xf5;        (* ADC (% r13) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4d; 0x11; 0xe8;        (* ADC (% r8) (% r13) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x4c; 0x8b; 0x1c; 0x24;  (* MOV (% r11) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x64; 0x24; 0x08;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x10;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x4d; 0x01; 0xc3;        (* ADD (% r11) (% r8) *)
  0x4d; 0x11; 0xcc;        (* ADC (% r12) (% r9) *)
  0x4d; 0x11; 0xd5;        (* ADC (% r13) (% r10) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x0f; 0xa4; 0xd5; 0x20;
                           (* SHLD (% rbp) (% r10) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x20;
                           (* SHLD (% r10) (% r9) (Imm8 (word 32)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x20;
                           (* SHLD (% r9) (% r8) (Imm8 (word 32)) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0x19; 0xea;        (* SBB (% r10) (% rbp) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc1;        (* ADD (% r9) (% r8) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4d; 0x11; 0xcd;        (* ADC (% r13) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x4c; 0x11; 0xf2;        (* ADC (% rdx) (% r14) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0xf7; 0xd0;        (* NOT (% rax) *)
  0x41; 0x89; 0xc0;        (* MOV (% r8d) (% eax) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x4d; 0x31; 0xc1;        (* XOR (% r9) (% r8) *)
  0x4c; 0x8d; 0x14; 0x00;  (* LEA (% r10) (%%% (rax,0,rax)) *)
  0x4d; 0x29; 0xd8;        (* SUB (% r8) (% r11) *)
  0x4d; 0x19; 0xe1;        (* SBB (% r9) (% r12) *)
  0x4d; 0x19; 0xea;        (* SBB (% r10) (% r13) *)
  0x49; 0x89; 0xc3;        (* MOV (% r11) (% rax) *)
  0x49; 0x19; 0xdb;        (* SBB (% r11) (% rbx) *)
  0x48; 0x89; 0xc3;        (* MOV (% rbx) (% rax) *)
  0x48; 0x19; 0xcb;        (* SBB (% rbx) (% rcx) *)
  0x48; 0x19; 0xd0;        (* SBB (% rax) (% rdx) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x48; 0x89; 0x5f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rbx) *)
  0x48; 0x89; 0x47; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rax) *)
  0x48; 0x83; 0xc4; 0x38;  (* ADD (% rsp) (Imm8 (word 56)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x8b; 0x56; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x8b; 0x5e; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x03; 0x02;        (* ADD (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x13; 0x4a; 0x08;  (* ADC (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x13; 0x42; 0x10;  (* ADC (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x13; 0x4a; 0x18;  (* ADC (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x13; 0x52; 0x20;  (* ADC (% r10) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x13; 0x5a; 0x28;  (* ADC (% r11) (Memop Quadword (%% (rdx,40))) *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0x89; 0xd6;              (* MOV (% esi) (% edx) *)
  0x48; 0x89; 0xf3;        (* MOV (% rbx) (% rsi) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x11; 0xf1;        (* ADC (% rcx) (% rsi) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let p384_jscalarmul_tmc = define_trimmed "p384_jscalarmul_tmc" p384_jscalarmul_mc;;

let P384_JSCALARMUL_EXEC = X86_MK_EXEC_RULE p384_jscalarmul_tmc;;

(* ------------------------------------------------------------------------- *)
(* The local routines are a blob from the end of the main code to the end of *)
(* the object (0x2d9 of the trimmed code), with no relocations. jsm_rel_<r>  *)
(* is the offset of routine r in the blob, jsm_off_<r> and jsm_len_<r> its   *)
(* offset in the object text and its length.                                 *)
(* ------------------------------------------------------------------------- *)

let jsm_off_digits = 733 and jsm_len_digits = 104 and jsm_rel_digits = 0;;
let jsm_off_table = 837 and jsm_len_table = 5599 and jsm_rel_table = 104;;
let jsm_off_conj = 6436 and jsm_len_conj = 377 and jsm_rel_conj = 5703;;
let jsm_off_planes = 6813 and jsm_len_planes = 97 and jsm_rel_planes = 6080;;
let jsm_off_transposeP = 6910 and jsm_len_transposeP = 1334 and jsm_rel_transposeP = 6177;;
let jsm_off_select = 8244 and jsm_len_select = 290 and jsm_rel_select = 7511;;
let jsm_off_selrows = 8534 and jsm_len_selrows = 647 and jsm_rel_selrows = 7801;;
let jsm_off_transposeS = 9181 and jsm_len_transposeS = 1334 and jsm_rel_transposeS = 8448;;
let jsm_off_start = 10515 and jsm_len_start = 279 and jsm_rel_start = 9782;;
let jsm_off_windows = 10794 and jsm_len_windows = 81 and jsm_rel_windows = 10061;;
let jsm_off_window = 10875 and jsm_len_window = 104 and jsm_rel_window = 10142;;
let jsm_off_dbltan = 10979 and jsm_len_dbltan = 158 and jsm_rel_dbltan = 10246;;
let jsm_off_dbl = 11137 and jsm_len_dbl = 114 and jsm_rel_dbl = 10404;;
let jsm_off_madd = 11251 and jsm_len_madd = 449 and jsm_rel_madd = 10518;;
let jsm_off_end = 11700 and jsm_len_end = 128 and jsm_rel_end = 10967;;
let jsm_off_mul = 11828 and jsm_len_mul = 1015 and jsm_rel_mul = 11095;;
let jsm_off_sqr = 12843 and jsm_len_sqr = 819 and jsm_rel_sqr = 12110;;
let jsm_off_add = 13662 and jsm_len_add = 158 and jsm_rel_add = 12929;;
let jsm_off_sub = 13820 and jsm_len_sub = 117 and jsm_rel_sub = 13087;;
let jsm_off_neg = 13937 and jsm_len_neg = 119 and jsm_rel_neg = 13204;;
let jsm_off_half = 14056 and jsm_len_half = 124 and jsm_rel_half = 13323;;
let jsm_off_triple = 14180 and jsm_len_triple = 239 and jsm_rel_triple = 13447;;
let jsm_off_optneg = 14419 and jsm_len_optneg = 156 and jsm_rel_optneg = 13686;;
let jsm_off_dot = 14575 and jsm_len_dot = 1911 and jsm_rel_dot = 13842;;
let jsm_off_dotsq = 16486 and jsm_len_dotsq = 1715 and jsm_rel_dotsq = 15753;;
let jsm_off_sqr2dot = 18201 and jsm_len_sqr2dot = 1732 and jsm_rel_sqr2dot = 17468;;
let jsm_off_sqrplus = 19933 and jsm_len_sqrplus = 950 and jsm_rel_sqrplus = 19200;;
let jsm_off_negsqr = 20883 and jsm_len_negsqr = 839 and jsm_rel_negsqr = 20150;;
let jsm_off_lazyadd = 21722 and jsm_len_lazyadd = 107 and jsm_rel_lazyadd = 20989;;
let jsm_blob0 = 733 and jsm_textsize = 21829 and jsm_main_ret = 732;;
let jsm_loop_digits = 27 and jsm_jump_digits = 99;;
let jsm_loop_windows = 22 and jsm_jump_windows = 68;;

let jsm_text,_,_ = load_elf_x86 (load_file "x86/p384/p384_jscalarmul.o");;

let jsm_sub name off len =
  define_word_list name (term_of_bytes (Bytes.sub jsm_text off len));;

let p384_jscalarmul_routines_mc =
  jsm_sub "p384_jscalarmul_routines_mc" jsm_blob0 (jsm_textsize - jsm_blob0);;

let P384_JSCALARMUL_ROUTINES_EXEC = X86_MK_EXEC_RULE p384_jscalarmul_routines_mc;;

let p384_jscalarmul_dot_mc = jsm_sub "p384_jscalarmul_dot_mc" jsm_off_dot jsm_len_dot;;

let P384_JSCALARMUL_DOT_EXEC = X86_MK_CORE_EXEC_RULE p384_jscalarmul_dot_mc;;

let p384_jscalarmul_negsqr_mc = jsm_sub "p384_jscalarmul_negsqr_mc" jsm_off_negsqr jsm_len_negsqr;;
let P384_JSCALARMUL_NEGSQR_EXEC = X86_MK_CORE_EXEC_RULE p384_jscalarmul_negsqr_mc;;
let p384_jscalarmul_dotsq_mc = jsm_sub "p384_jscalarmul_dotsq_mc" jsm_off_dotsq jsm_len_dotsq;;
let P384_JSCALARMUL_DOTSQ_EXEC = X86_MK_CORE_EXEC_RULE p384_jscalarmul_dotsq_mc;;
let p384_jscalarmul_sqr2dot_mc = jsm_sub "p384_jscalarmul_sqr2dot_mc" jsm_off_sqr2dot jsm_len_sqr2dot;;
let P384_JSCALARMUL_SQR2DOT_EXEC = X86_MK_CORE_EXEC_RULE p384_jscalarmul_sqr2dot_mc;;
let p384_jscalarmul_sqrplus_mc = jsm_sub "p384_jscalarmul_sqrplus_mc" jsm_off_sqrplus jsm_len_sqrplus;;
let P384_JSCALARMUL_SQRPLUS_EXEC = X86_MK_CORE_EXEC_RULE p384_jscalarmul_sqrplus_mc;;
let p384_jscalarmul_lazyadd_mc = jsm_sub "p384_jscalarmul_lazyadd_mc" jsm_off_lazyadd jsm_len_lazyadd;;
let P384_JSCALARMUL_LAZYADD_EXEC = X86_MK_CORE_EXEC_RULE p384_jscalarmul_lazyadd_mc;;

(* ------------------------------------------------------------------------- *)
(* An accumulation identity: run the steps snums (accumulating anums), then  *)
(* prove tm (an equation of nums, its right side a bignum_of_wordlist of the *)
(* step words) from the accumulated carries, and drop the carry facts. The   *)
(* names expanded on the left (the digitized inputs) are given in exps.      *)
(* ------------------------------------------------------------------------- *)

let JSM_BITVAL_SMALL = prove
 (`!b. (2 EXP 64 <= bitval b) <=> F`,
  GEN_TAC THEN MP_TAC(SPEC `b:bool` BITVAL_BOUND) THEN ARITH_TAC);;

let JSM_ACC_IDENTITY_TTAC ttac execth anums snums exps tm =
  X86_ACCSTEPS_TAC execth anums snums THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL; JSM_BITVAL_SMALL;
                              BITVAL_CLAUSES]) THEN
  SUBGOAL_THEN tm ttac THENL
   [MAP_EVERY EXPAND_TAC exps THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_0] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];;

let JSM_ACC_IDENTITY_TAC = JSM_ACC_IDENTITY_TTAC ASSUME_TAC;;

(* The top word of a 13-word value below 4 * 2^768 is at most 3. *)

let JSM_TOP13_LEMMA = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12:int64.
      bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9;w10;w11;w12] <
      4 * 2 EXP 768
      ==> val w12 <= 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The reduction of the fused local routines (dot, dotsq, sqr2dot, sqrplus,  *)
(* negsqr): a 13-word value V = l + 2^384 * h + 2^768 * h6 (l in the frame,  *)
(* h in R8..R13, h6 <= 3 in the frame at offset 48) to V MOD p_384, or to    *)
(* p_384 - V MOD p_384 (negsqr), by two 3-word folds. Since p_384 = 2^384 -  *)
(* c with c = 2^128 + 2^96 - 2^32 + 1, a fold adds c * H for a 4-word H      *)
(* (3 words and a small top word) read from 6 words up: c * H = H + 2^128 *  *)
(* H + 2^64 * s - s with s = 2^32 * H formed by shl and shld. The first fold *)
(* (words 9..12 onto words 3..8) adds 2^384 as a bias, which the final       *)
(* correction removes: it adds p_384 unless the second fold (words 6..9 onto *)
(* words 0..5) carries out of 2^384.                                         *)
(* ------------------------------------------------------------------------- *)

let jsm_shl32_lemma = prove
 (`!x. (2 EXP 32 * x) MOD 2 EXP 64 = 2 EXP 32 * x MOD 2 EXP 32`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  REWRITE_TAC[MOD_MULT2]);;

let jsm_shift4_lemma = prove
 (`!g0 g1 g2 g3:int64.
      val g3 < 2 EXP 32
      ==> &(val(word_shl g0 32)) +
          &2 pow 64 *
          &(val(word_subword ((word_join:int64->int64->int128) g1 g0) (32,64)
                :int64)) +
          &2 pow 128 *
          &(val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
                :int64)) +
          &2 pow 192 *
          &(val(word_subword ((word_join:int64->int64->int128) g3 g2) (32,64)
                :int64)):real =
          &2 pow 32 * &(bignum_of_wordlist [g0;g1;g2;g3])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[jsm_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(g0:int64)`; `val(g1:int64)`; `val(g2:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let jsm_wrap_lemma = prove
 (`!k x y b c.
        &0 <= x /\ x < &2 pow k /\ &0 <= y /\ y < &2 pow k /\
        x = y + &2 pow k * (&(bitval b) - &(bitval c))
        ==> x = y`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let jsm_top4_lemma = prove
 (`!g0 g1 g2 g3:int64.
      val g3 <= 3 ==> bignum_of_wordlist [g0;g1;g2;g3] < 2 EXP 194`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
   [`g0:int64`; `g1:int64`; `g2:int64`] THEN
  ASM_ARITH_TAC);;

let jsm_plus1_lemma = prove
 (`!g:int64. val g <= 3 ==> val(word_add g (word 1):int64) = val g + 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64; VAL_WORD_1] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let jsm_bitval3_lemma = prove
 (`!b. val(word(bitval b):int64) <= 3`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
  MP_TAC(SPEC `b:bool` BITVAL_BOUND) THEN ARITH_TAC);;

(* The value p_384 - (V MOD p_384) for the two values of V MOD p_384. *)

let JSM_NEG_CASE1 = prove
 (`!t. 2 EXP 384 <= t /\ t < 2 EXP 384 + p_384
       ==> &(p_384 - (t - 2 EXP 384)):real = &p_384 - (&t - &2 pow 384)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t - 2 EXP 384 <= p_384` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; REAL_OF_NUM_POW]);;

let JSM_NEG_CASE0 = prove
 (`!t. 340282367000166625977638945021017194497 <= t /\ t < 2 EXP 384
       ==> &(p_384 - (t - 340282367000166625977638945021017194497)):real =
           &2 pow 384 - &t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t - 340282367000166625977638945021017194497 <= p_384`
  ASSUME_TAC THENL [REWRITE_TAC[p_384] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN REWRITE_TAC[p_384] THEN
  REAL_ARITH_TAC);;

(* Step-numbered variables: the script below is written for a reduction that *)
(* starts after state s0 (canonical step k is state s(n0 + k)), with the      *)
(* words l0..l5, h0..h6 of V, instantiated by JSM_FOLD3_INST.                 *)

let jsm_stepname s =
  let digit c = mem c (explode "0123456789") in
  let rec split acc l =
    match l with
      "_"::"s"::(_::_ as ds) when forall digit ds ->
        Some(implode(rev acc),int_of_string(implode ds))
    | c::t -> split (c::acc) t
    | [] -> None in
  split [] (explode s);;

let jsm_shift_vars d tm =
  let shift v =
    let s,ty = dest_var v in
    match jsm_stepname s with
      Some(p,n) -> [mk_var(p^"_s"^string_of_int(n + d),ty),v]
    | None -> [] in
  if d = 0 then tm else vsubst (flat(map shift (frees tm))) tm;;

let JSM_DELTA_REAL =
  REAL_RAT_REDUCE_CONV `&2 pow 128 + &2 pow 96 - &2 pow 32 + &1:real`;;

let JSM_FOLD3_INST n0 lw hw tw =
  let pvs = map (fun i -> mk_var("l"^string_of_int i,`:int64`)) (0--5) @
            map (fun i -> mk_var("h"^string_of_int i,`:int64`)) (0--6) in
  vsubst (zip (lw @ hw @ [tw]) pvs) o jsm_shift_vars n0;;

(* One fold: the sub/sbb chain (canonical steps a..a+4, from x - shl) is   *)
(* x + (2^64 - 1) * 2^32 * H for the 4-word H with top word <= 3.          *)

let JSM_FOLD_SBB_TAC RI x hs tw a =
  let sv k = RI(mk_var("sum_s"^string_of_int k,`:int64`)) in
  let five = mk_list(map sv (a--(a+4)),`:int64`) in
  let bh = mk_comb(`bignum_of_wordlist`,mk_list(hs @ [tw],`:int64`)) in
  let goal = mk_eq(mk_comb(`(&):num->real`,mk_comb(`bignum_of_wordlist`,five)),
                   subst [x,`x:int64`; bh,`h:num`]
                     `&(val(x:int64)) + (&2 pow 64 - &1) * &2 pow 32 * &h:real`) in
  let tw3 = subst [tw,`t:int64`] `val(t:int64) <= 3` in
  let bnd = REWRITE_RULE[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW]
              (SPECL hs (MATCH_MP jsm_top4_lemma (ASSUME tw3))) in
  SUBGOAL_THEN goal ASSUME_TAC THENL
   [MATCH_MP_TAC jsm_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC
     [`320`; RI(mk_var("carry_s"^string_of_int(a+4),`:bool`)); `F`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[REAL_POS];
      MP_TAC(SPEC x VAL_BOUND_64) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW] THEN
      MP_TAC bnd THEN MP_TAC(SPEC bh REAL_POS) THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REAL_ARITH_TAC;
      MP_TAC(SPECL (hs @ [tw]) jsm_shift4_lemma) THEN
      ANTS_TAC THENL [MP_TAC(ASSUME tw3) THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                  BITVAL_CLAUSES] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,
                  mk_comb(`val:int64->num`,sv(a+4))),`2 EXP 35`))
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    MP_TAC(ASSUME goal) THEN MP_TAC bnd THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     (x :: map sv (a--(a+3))) THEN
    MP_TAC(SPEC bh REAL_POS) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_LT] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REAL_ARITH_TAC;
    ALL_TAC];;

(* The whole reduction. execth: the EXEC theorem; n0: the state number      *)
(* before the reduction; lw, hw: the 6 + 6 words of V (terms); tw: the 13th *)
(* word, with val tw <= 3 among the assumptions; neg: the negated ending.    *)
(* The goal: the postcondition says bignum_from_memory (z,6) s = V MOD p_384 *)
(* (or p_384 - V MOD p_384) with V = bignum_of_wordlist (lw @ hw @ [tw]).    *)

let JSM_FOLD3_STAGE stage execth n0 lw hw tw neg =
  let RI = JSM_FOLD3_INST n0 lw hw tw
  and N = map (fun i -> i + n0) in
  let sv k = RI(mk_var("sum_s"^string_of_int k,`:int64`)) in
  let w i = el i lw and hh i = el i hw in
  let tw3 = ASSUME(subst [tw,`t:int64`] `val(t:int64) <= 3`) in
  let decarry b = REWRITE_RULE[GSYM REAL_OF_NUM_LE]
    (MATCH_MP (ARITH_RULE `x < 2 EXP 35 ==> x <= 34359738367`)
              (ASSUME(mk_comb(mk_comb(`(<):num->num->bool`,
                  mk_comb(`val:int64->num`,b)),`2 EXP 35`)))) in
  match stage with
  1 ->
  (*** Fold 1: words 9..12 onto words 3..8, with the bias 2^384 ***)

  X86_STEPS_TAC execth (N(1--6)) THEN
  X86_ACCSTEPS_TAC execth (N(7--12)) (N(7--12)) THEN
  X86_STEPS_TAC execth (N(13--17)) THEN
  X86_ACCSTEPS_TAC execth (N(18--22)) (N(18--22)) THEN
  JSM_FOLD_SBB_TAC RI (sv 7) [hh 3; hh 4; hh 5] tw 18 THEN
  X86_ACCSTEPS_TAC execth (N((23--30) @ [32])) (N(23--33)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP jsm_plus1_lemma tw3]) THEN
  SUBGOAL_THEN (RI
   `&(bignum_of_wordlist
       [sum_s18; sum_s26; sum_s27; sum_s28; sum_s29; sum_s30;
        word(bitval carry_s30)]):real =
    &(bignum_of_wordlist [l3;l4;l5;h0;h1;h2]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [h3;h4;h5;h6]) + &2 pow 192`)
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && free_in (sv 22) (concl th) &&
      free_in (sv 18) (concl th))) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      GEN_DECARRY_RULE [decarry (sv 22); REWRITE_RULE[GSYM REAL_OF_NUM_LE] tw3]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)]
  | 2 ->
  (*** Fold 2: words 6..9 onto words 0..5 ***)

  X86_STEPS_TAC execth (N(34--37)) THEN
  X86_ACCSTEPS_TAC execth (N(38--43)) (N(38--43)) THEN
  X86_STEPS_TAC execth (N(44--48)) THEN
  X86_ACCSTEPS_TAC execth (N(49--53)) (N(49--53)) THEN
  ASSUME_TAC(ISPEC (RI `carry_s30:bool`) jsm_bitval3_lemma) THEN
  JSM_FOLD_SBB_TAC RI (sv 38) [sv 28; sv 29; sv 30]
    (RI `word(bitval carry_s30):int64`) 49 THEN
  X86_ACCSTEPS_TAC execth (N(54--61)) (N(54--61)) THEN
  SUBGOAL_THEN (RI
   `&(bignum_of_wordlist
       [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60; sum_s61;
        word(bitval carry_s61)]):real =
    &(bignum_of_wordlist [l0;l1;l2;sum_s18;sum_s26;sum_s27]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s28;sum_s29;sum_s30;word(bitval carry_s30)])`)
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && free_in (sv 53) (concl th) &&
      free_in (sv 49) (concl th))) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      GEN_DECARRY_RULE
       [decarry (sv 53);
        REWRITE_RULE[GSYM REAL_OF_NUM_LE]
         (ISPEC (RI `carry_s30:bool`) jsm_bitval3_lemma)]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)]
  | 3 ->
  (*** V + 2^384 = (g + 2^192 * q) * p_384 + t with c <= t < 2^384 + p_384, ***)
  (*** in num arithmetic over the bignums as atoms                         ***)

  let w2_t = RI `bignum_of_wordlist [l0;l1;l2;sum_s18;sum_s26;sum_s27]`
  and q2_t = RI `bignum_of_wordlist [sum_s28;sum_s29;sum_s30;word(bitval carry_s30)]`
  and t7_t = RI `bignum_of_wordlist [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60;
                                     sum_s61; word(bitval carry_s61)]`
  and f1_t = RI `bignum_of_wordlist [sum_s18; sum_s26; sum_s27; sum_s28; sum_s29;
                                     sum_s30; word(bitval carry_s30)]`
  and w1_t = RI `bignum_of_wordlist [l3;l4;l5;h0;h1;h2]`
  and q1_t = RI `bignum_of_wordlist [h3;h4;h5;h6]`
  and l3_t = RI `bignum_of_wordlist [l0;l1;l2]`
  and v_t = RI `bignum_of_wordlist [l0;l1;l2;l3;l4;l5;h0;h1;h2;h3;h4;h5;h6]` in
  let split2 = mk_eq(subst [l3_t,`l3:num`; f1_t,`f1:num`] `l3 + 2 EXP 192 * f1:num`,
                     subst [w2_t,`w2:num`; q2_t,`q2:num`] `w2 + 2 EXP 384 * q2:num`)
  and bw2 = mk_binop `(<):num->num->bool` w2_t `2 EXP 384` in
  let NUMID_TAC lt =
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhand(concl th)) = `:real` &&
      lhand(concl th) = mk_comb(`(&):num->real`,lt))) THEN
    PURE_REWRITE_TAC[JSM_DELTA_REAL] THEN
    PURE_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD;
                     REAL_OF_NUM_EQ] THEN DISCH_TAC in
  SUBGOAL_THEN (RI
   `bignum_of_wordlist [l0;l1;l2;l3;l4;l5;h0;h1;h2;h3;h4;h5;h6] + 2 EXP 384 =
    (bignum_of_wordlist [sum_s28;sum_s29;sum_s30;word(bitval carry_s30)] +
     2 EXP 192 * bignum_of_wordlist [h3;h4;h5;h6]) * p_384 +
    bignum_of_wordlist
     [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60; sum_s61;
      word(bitval carry_s61)] /\
    340282367000166625977638945021017194497 <=
    bignum_of_wordlist
     [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60; sum_s61;
      word(bitval carry_s61)] /\
    bignum_of_wordlist
     [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60; sum_s61;
      word(bitval carry_s61)] < 2 EXP 384 + p_384`)
  STRIP_ASSUME_TAC THENL
   [NUMID_TAC t7_t THEN NUMID_TAC f1_t THEN
    SUBGOAL_THEN (mk_eq(v_t,
      subst [l3_t,`l3:num`; w1_t,`w1:num`; q1_t,`q1:num`]
       `l3 + 2 EXP 192 * w1 + 2 EXP 576 * q1:num`)) ASSUME_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN split2 ASSUME_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN bw2 ASSUME_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (mk_binop `(<):num->num->bool` q2_t `2 EXP 194`) ASSUME_TAC THENL
     [MATCH_MP_TAC jsm_top4_lemma THEN
      REWRITE_TAC[VAL_WORD_BITVAL] THEN
      MP_TAC(SPEC (RI `carry_s30:bool`) BITVAL_BOUND) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_binop `(<=):num->num->bool` `1` q2_t) ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~(x = 0) ==> 1 <= x`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = split2)) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = f1_t)) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = bw2)) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
       let c = concl th in
       ((is_eq c && type_of(lhand c) = `:num`) ||
        is_binop `(<):num->num->bool` c ||
        is_binop `(<=):num->num->bool` c) &&
       exists (fun t -> free_in t c) [t7_t; f1_t; v_t; w2_t; q2_t]))) THEN
    REWRITE_TAC[p_384] THEN
    MAP_EVERY (fun (v,t) -> SPEC_TAC(t,v))
     [`q1:num`,q1_t; `w1:num`,w1_t; `l3:num`,l3_t; `v:num`,v_t;
      `f1:num`,f1_t; `t7:num`,t7_t; `q2:num`,q2_t; `w2:num`,w2_t] THEN
    REPEAT GEN_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC (RI
   `t = bignum_of_wordlist
         [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60; sum_s61;
          word(bitval carry_s61)]`)
  | 4 ->
  (*** The value of t as 6 words and bit 384 ***)

  SUBGOAL_THEN (RI
   `t = bignum_of_wordlist
         [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60; sum_s61] +
        2 EXP 384 * bitval carry_s61`)
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[bignum_of_wordlist; VAL_WORD_BITVAL] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (RI
   `bignum_of_wordlist
     [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60; sum_s61] < 2 EXP 384`)
  ASSUME_TAC THENL [BOUNDER_TAC[]; ALL_TAC]
  | _ ->
  (*** The final correction ***)

  let MOD_TAC =
    SUBGOAL_THEN (RI
     `(bignum_of_wordlist [l0;l1;l2;l3;l4;l5;h0;h1;h2;h3;h4;h5;h6]) MOD p_384 =
      if carry_s61 then t - 2 EXP 384
      else t - 340282367000166625977638945021017194497`)
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
       (fun th -> let c = concl th in
                  not(is_eq c && type_of(lhand c) = `:real`) &&
                  (free_in `t:num` c || free_in (sv 30) c)))) THEN
      REWRITE_TAC[p_384] THEN
      BOOL_CASES_TAC (RI `carry_s61:bool`) THEN
      REWRITE_TAC[BITVAL_CLAUSES] THEN REPEAT STRIP_TAC THENL
       [EXISTS_TAC (RI `bignum_of_wordlist [sum_s28;sum_s29;sum_s30;
                         word(bitval carry_s30)] +
                       2 EXP 192 * bignum_of_wordlist [h3;h4;h5;h6]`) THEN
        ASM_ARITH_TAC;
        EXISTS_TAC (RI `(bignum_of_wordlist [sum_s28;sum_s29;sum_s30;
                         word(bitval carry_s30)] +
                       2 EXP 192 * bignum_of_wordlist [h3;h4;h5;h6]) - 1`) THEN
        ASM_ARITH_TAC];
      ALL_TAC] in
  if not neg then
    X86_STEPS_TAC execth (N(62--67)) THEN
    X86_ACCSTEPS_TAC execth (N(68--73)) (N(68--79)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC
     [`384`;
      RI `(if carry_s61 then &t - &2 pow 384
           else &t - &340282367000166625977638945021017194497):real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REWRITE_TAC[p_384] THEN ARITH_TAC;
      REWRITE_TAC[p_384] THEN ARITH_TAC;
      ALL_TAC;
      MOD_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
       (fun th -> let c = concl th in
                  not(is_eq c && type_of(lhand c) = `:real`) &&
                  free_in `t:num` c))) THEN
      BOOL_CASES_TAC (RI `carry_s61:bool`) THEN
      REWRITE_TAC[BITVAL_CLAUSES; REAL_OF_NUM_POW] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = `t:num` &&
                not(is_var(rhs(concl th))))) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    BOOL_CASES_TAC (RI `carry_s61:bool`) THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REAL_INTEGER_TAC
  else
    let c61 = RI `carry_s61:bool` in
    let b6 = RI `bignum_of_wordlist [sum_s49; sum_s57; sum_s58; sum_s59; sum_s60;
                                     sum_s61]` in
    X86_STEPS_TAC execth (N(62--68)) THEN
    X86_ACCSTEPS_TAC execth (N([69;70;71;73;75;76])) (N(69--82)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    MOD_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    SUBGOAL_THEN (subst [c61,`c:bool`]
     `&(p_384 - (if c then t - 2 EXP 384
                 else t - 340282367000166625977638945021017194497)):real =
      if c then &p_384 - (&t - &2 pow 384) else &2 pow 384 - &t`)
    SUBST1_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check
       (fun th -> let c = concl th in
                  not(is_eq c && type_of(lhand c) = `:real`) &&
                  free_in `t:num` c))) THEN
      BOOL_CASES_TAC c61 THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC JSM_NEG_CASE1; MATCH_MP_TAC JSM_NEG_CASE0] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
       (fun th -> let c = concl th in
                  not(is_eq c && type_of(lhand c) = `:real`) &&
                  (free_in `t:num` c || free_in b6 c)))) THEN
      BOOL_CASES_TAC c61 THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      REWRITE_TAC[p_384; GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_LE;
                  GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
       (fun th -> let c = concl th in
                  not(is_eq c && type_of(lhand c) = `:real`) &&
                  (free_in `t:num` c || free_in b6 c)))) THEN
      BOOL_CASES_TAC c61 THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      REWRITE_TAC[p_384; GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_LE;
                  GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = `t:num` &&
                not(is_var(rhs(concl th))))) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    BOOL_CASES_TAC c61 THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REAL_INTEGER_TAC;;

let JSM_FOLD3_TAC execth n0 lw hw tw neg =
  MAP_EVERY (fun k -> JSM_FOLD3_STAGE k execth n0 lw hw tw neg) (1--5);;

(* ------------------------------------------------------------------------- *)
(* The local routine lazyadd: z = a + b if a + b < 2^384, else a + b -       *)
(* p_384 (adding 2^384 - p_384 to the low 384 bits), for a <= p_384 and      *)
(* b < 2^384, so that z < 2^384 and z == a + b (mod p_384). The core, after  *)
(* the push of rbx, then the subroutine form.                                *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmul_lazyadd_goal =
  subst [mk_small_numeral jsm_len_lazyadd,`len:num`;
         mk_small_numeral (jsm_len_lazyadd - 2),`endoff:num`]
 `!z x y m n pc.
        nonoverlapping (word pc,len) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p384_jscalarmul_lazyadd_mc) /\
                  read RIP s = word(pc + 1) /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = word (pc + endoff) /\
                  (m <= p_384
                   ==> bignum_from_memory (z,6) s =
                       if m + n < 2 EXP 384 then m + n else (m + n) - p_384))
          (MAYCHANGE [RIP; RSI; RAX; RBX; RCX; RDX; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,6)])`;;

let JSM_LAZYADD_ARITH = prove
 (`!m n lo c.
        m <= p_384 /\ n < 2 EXP 384 /\ lo < 2 EXP 384 /\
        m + n = 2 EXP 384 * bitval c + lo
        ==> (if m + n < 2 EXP 384 then m + n else (m + n) - p_384) =
            lo + bitval c * 340282367000166625977638945021017194497 /\
            lo + bitval c * 340282367000166625977638945021017194497 <
            2 EXP 384`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P384_JSCALARMUL_LAZYADD_CORE = time prove
 (p384_jscalarmul_lazyadd_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "m_" `read (memory :> bytes (x,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "n_" `read (memory :> bytes (y,8 * 6)) s0` THEN
  SUBGOAL_THEN `m < 2 EXP 384 /\ n < 2 EXP 384` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN CONJ_TAC THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  X86_ACCSTEPS_TAC P384_JSCALARMUL_LAZYADD_EXEC (7--12) (1--12) THEN
  SUBGOAL_THEN
   `m + n =
    2 EXP 384 * bitval carry_s12 +
    bignum_of_wordlist [sum_s7; sum_s8; sum_s9; sum_s10; sum_s11; sum_s12]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ABBREV_TAC
   `lo = bignum_of_wordlist [sum_s7; sum_s8; sum_s9; sum_s10; sum_s11; sum_s12]` THEN
  SUBGOAL_THEN `lo < 2 EXP 384` ASSUME_TAC THENL
   [EXPAND_TAC "lo" THEN BOUNDER_TAC[]; ALL_TAC] THEN
  X86_STEPS_TAC P384_JSCALARMUL_LAZYADD_EXEC (13--17) THEN
  X86_ACCSTEPS_TAC P384_JSCALARMUL_LAZYADD_EXEC (18--23) (18--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `lo:num`; `carry_s12:bool`]
    JSM_LAZYADD_ARITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POS];
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[REAL_POS];
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_POW];
    REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  EXPAND_TAC "lo" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  BOOL_CASES_TAC `carry_s12:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REAL_INTEGER_TAC);;

let P384_JSCALARMUL_LAZYADD_CALL = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 8),8) (x,8 * 6) /\
        nonoverlapping (word_sub stackpointer (word 8),8) (y,8 * 6) /\
        nonoverlapping (z,8 * 6) (word_sub stackpointer (word 8),16) /\
        ALL (nonoverlapping (word pc,LENGTH p384_jscalarmul_lazyadd_mc))
            [(z,8 * 6); (word_sub stackpointer (word 8),8)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_lazyadd_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (m <= p_384
                   ==> bignum_from_memory (z,6) s =
                       if m + n < 2 EXP 384 then m + n else (m + n) - p_384))
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bignum(z,6);
                         memory :> bytes(word_sub stackpointer (word 8),8)])`,
  X86_PROMOTE_RETURN_STACK_TAC p384_jscalarmul_lazyadd_mc
    P384_JSCALARMUL_LAZYADD_CORE `[RBX]` 8);;

(* ------------------------------------------------------------------------- *)
(* The local routine negsqr: z = p_384 - (a^2 MOD p_384), in (0,p_384], for  *)
(* a < 2^384: the square of bignum_sqr_p384, a zero 13th word and the        *)
(* reduction with the negated ending.                                        *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmul_negsqr_goal =
  subst [mk_small_numeral jsm_len_negsqr,`len:num`;
         mk_small_numeral (jsm_len_negsqr - 15),`endoff:num`]
 `!z x a pc stackpointer.
        ALL (nonoverlapping (stackpointer,56))
            [(word pc,len); (x,8 * 6); (z,8 * 6)] /\
        nonoverlapping (word pc,len) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p384_jscalarmul_negsqr_mc) /\
                  read RIP s = word(pc + 14) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,6) s = a)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,6) s = p_384 - (a EXP 2) MOD p_384)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(stackpointer,56)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let P384_JSCALARMUL_NEGSQR_CORE = time prove
 (p384_jscalarmul_negsqr_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `a:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 6)) s0` THEN
  JSM_ACC_IDENTITY_TTAC SUBST1_TAC P384_JSCALARMUL_NEGSQR_EXEC (1--94) (1--94)
   ["a"]
   `a EXP 2 =
    bignum_of_wordlist
     [mullo_s55; sum_s58; sum_s63; sum_s65; sum_s70; sum_s72;
      sum_s77; sum_s79; sum_s84; sum_s86; sum_s91; sum_s94; word 0]` THEN
  X86_STEPS_TAC P384_JSCALARMUL_NEGSQR_EXEC [95] THEN
  SUBGOAL_THEN `val(word 0:int64) <= 3` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  JSM_FOLD3_TAC P384_JSCALARMUL_NEGSQR_EXEC 95
   [`mullo_s55:int64`; `sum_s58:int64`; `sum_s63:int64`; `sum_s65:int64`;
    `sum_s70:int64`; `sum_s72:int64`]
   [`sum_s77:int64`; `sum_s79:int64`; `sum_s84:int64`; `sum_s86:int64`;
    `sum_s91:int64`; `sum_s94:int64`]
   `word 0:int64` true);;

let P384_JSCALARMUL_NEGSQR_CALL = time prove
 (`!z x a pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 104),112))
            [(word pc,LENGTH p384_jscalarmul_negsqr_mc); (x,8 * 6)] /\
        ALL (nonoverlapping (z,8 * 6))
            [(word pc,LENGTH p384_jscalarmul_negsqr_mc);
             (word_sub stackpointer (word 104),112)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_negsqr_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,6) s = a)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = p_384 - (a EXP 2) MOD p_384)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 104),104)])`,
  X86_PROMOTE_RETURN_STACK_TAC p384_jscalarmul_negsqr_mc P384_JSCALARMUL_NEGSQR_CORE
    `[RBX; RBP; R12; R13; R14; R15]` 104);;

(* ------------------------------------------------------------------------- *)
(* The local routine sqrplus: z = (a^2 + 2 * b) MOD p_384 for a, b < 2^384:  *)
(* the off-diagonal products of a^2 (the code of bignum_sqr_p384), b added   *)
(* to them, the doubling and the diagonal products (13 words), and the       *)
(* reduction.                                                                *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmul_sqrplus_goal =
  subst [mk_small_numeral jsm_len_sqrplus,`len:num`;
         mk_small_numeral (jsm_len_sqrplus - 18),`endoff:num`]
 `!z x y a b pc stackpointer.
        ALL (nonoverlapping (stackpointer,176))
            [(word pc,len); (x,8 * 6); (y,8 * 6); (z,8 * 6)] /\
        nonoverlapping (word pc,len) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p384_jscalarmul_sqrplus_mc) /\
                  read RIP s = word(pc + 17) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,6) s = (a EXP 2 + 2 * b) MOD p_384)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(stackpointer,176)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let P384_JSCALARMUL_SQRPLUS_CORE = time prove
 (p384_jscalarmul_sqrplus_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`;
    `a:num`; `b:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (y,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 6)) s0` THEN
  SUBGOAL_THEN `a < 2 EXP 384 /\ b < 2 EXP 384` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN CONJ_TAC THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  JSM_ACC_IDENTITY_TAC P384_JSCALARMUL_SQRPLUS_EXEC (1--120) (1--120)
   ["a"; "b"]
   `a EXP 2 + 2 * b =
    bignum_of_wordlist
     [sum_s76; sum_s79; sum_s84; sum_s86; sum_s91; sum_s93;
      sum_s98; sum_s100; sum_s105; sum_s107; sum_s112; sum_s114;
      sum_s119]` THEN
  SUBGOAL_THEN `val(sum_s119:int64) <= 3` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL
     [`sum_s76:int64`; `sum_s79:int64`; `sum_s84:int64`; `sum_s86:int64`;
      `sum_s91:int64`; `sum_s93:int64`; `sum_s98:int64`; `sum_s100:int64`;
      `sum_s105:int64`; `sum_s107:int64`; `sum_s112:int64`; `sum_s114:int64`;
      `sum_s119:int64`] JSM_TOP13_LEMMA) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `a EXP 2 + 2 * b`
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    SUBGOAL_THEN `a EXP 2 < 2 EXP 768` MP_TAC THENL
     [REWRITE_TAC[EXP_2; ARITH_RULE `2 EXP 768 = 2 EXP 384 * 2 EXP 384`] THEN
      MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `b < 2 EXP 384` THEN ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `a EXP 2 + 2 * b`
      then SUBST1_TAC th else NO_TAC) THEN
  X86_STEPS_TAC P384_JSCALARMUL_SQRPLUS_EXEC [121] THEN
  JSM_FOLD3_TAC P384_JSCALARMUL_SQRPLUS_EXEC 121
   [`sum_s76:int64`; `sum_s79:int64`; `sum_s84:int64`; `sum_s86:int64`;
    `sum_s91:int64`; `sum_s93:int64`]
   [`sum_s98:int64`; `sum_s100:int64`; `sum_s105:int64`; `sum_s107:int64`;
    `sum_s112:int64`; `sum_s114:int64`]
   `sum_s119:int64` false);;

let P384_JSCALARMUL_SQRPLUS_CALL = time prove
 (`!z x y a b pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 224),232))
            [(word pc,LENGTH p384_jscalarmul_sqrplus_mc);
             (x,8 * 6); (y,8 * 6)] /\
        ALL (nonoverlapping (z,8 * 6))
            [(word pc,LENGTH p384_jscalarmul_sqrplus_mc);
             (word_sub stackpointer (word 224),232)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_sqrplus_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = (a EXP 2 + 2 * b) MOD p_384)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 224),224)])`,
  X86_PROMOTE_RETURN_STACK_TAC p384_jscalarmul_sqrplus_mc P384_JSCALARMUL_SQRPLUS_CORE
    `[RBX; RBP; R12; R13; R14; R15]` 224);;

(* ------------------------------------------------------------------------- *)
(* The local routine sqr2dot: z = (a^2 + 2 * b * c) MOD p_384 for a, b, c <  *)
(* 2^384: b * c (the rows of bignum_mul_p384) stored in the frame, the       *)
(* off-diagonal products of a^2 with b * c added to them, the doubling and   *)
(* the diagonal products (13 words), and the reduction.                      *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmul_sqr2dot_goal =
  subst [mk_small_numeral jsm_len_sqr2dot,`len:num`;
         mk_small_numeral (jsm_len_sqr2dot - 18),`endoff:num`]
 `!z x y u a b c pc stackpointer.
        ALL (nonoverlapping (stackpointer,176))
            [(word pc,len); (x,8 * 6); (y,8 * 6); (u,8 * 6); (z,8 * 6)] /\
        nonoverlapping (word pc,len) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p384_jscalarmul_sqr2dot_mc) /\
                  read RIP s = word(pc + 17) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y; u] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b /\
                  bignum_from_memory (u,6) s = c)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,6) s = (a EXP 2 + 2 * (b * c)) MOD p_384)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(stackpointer,176)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let P384_JSCALARMUL_SQR2DOT_CORE = time prove
 (p384_jscalarmul_sqr2dot_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `u:int64`;
    `a:num`; `b:num`; `c:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (y,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "u_" `read (memory :> bytes (u,8 * 6)) s0` THEN
  SUBGOAL_THEN `a < 2 EXP 384 /\ b < 2 EXP 384 /\ c < 2 EXP 384`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"] THEN REPEAT CONJ_TAC THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** b * c ***)

  JSM_ACC_IDENTITY_TTAC SUBST1_TAC P384_JSCALARMUL_SQR2DOT_EXEC
   (1--128) (1--128) ["b"; "c"]
   `b * c =
    bignum_of_wordlist
     [mullo_s6; sum_s22; sum_s44; sum_s66; sum_s88; sum_s110;
      sum_s114; sum_s117; sum_s120; sum_s123; sum_s126; sum_s128]` THEN

  (*** a^2 + 2 * b * c ***)

  X86_STEPS_TAC P384_JSCALARMUL_SQR2DOT_EXEC (129--135) THEN
  JSM_ACC_IDENTITY_TAC P384_JSCALARMUL_SQR2DOT_EXEC (136--252) (136--252)
   ["a"]
   `a EXP 2 + 2 *
    bignum_of_wordlist
     [mullo_s6; sum_s22; sum_s44; sum_s66; sum_s88; sum_s110;
      sum_s114; sum_s117; sum_s120; sum_s123; sum_s126; sum_s128] =
    bignum_of_wordlist
     [sum_s208; sum_s211; sum_s216; sum_s218; sum_s223; sum_s225;
      sum_s230; sum_s232; sum_s237; sum_s239; sum_s244; sum_s246;
      sum_s251]` THEN
  SUBGOAL_THEN `val(sum_s251:int64) <= 3` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL
     [`sum_s208:int64`; `sum_s211:int64`; `sum_s216:int64`; `sum_s218:int64`;
      `sum_s223:int64`; `sum_s225:int64`; `sum_s230:int64`; `sum_s232:int64`;
      `sum_s237:int64`; `sum_s239:int64`; `sum_s244:int64`; `sum_s246:int64`;
      `sum_s251:int64`] JSM_TOP13_LEMMA) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
         is_binop `(+):num->num->num` (lhs(concl th)) &&
         lhand(lhs(concl th)) = `a EXP 2`
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    SUBGOAL_THEN
     `bignum_of_wordlist
       [mullo_s6; sum_s22; sum_s44; sum_s66; sum_s88; sum_s110;
        sum_s114; sum_s117; sum_s120; sum_s123; sum_s126; sum_s128] <
      2 EXP 768`
    MP_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `a EXP 2 < 2 EXP 768` MP_TAC THENL
     [REWRITE_TAC[EXP_2; ARITH_RULE `2 EXP 768 = 2 EXP 384 * 2 EXP 384`] THEN
      MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[];
      ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
         is_binop `(+):num->num->num` (lhs(concl th)) &&
         lhand(lhs(concl th)) = `a EXP 2`
      then SUBST1_TAC th else NO_TAC) THEN

  (*** The reduction ***)

  X86_STEPS_TAC P384_JSCALARMUL_SQR2DOT_EXEC [253] THEN
  JSM_FOLD3_TAC P384_JSCALARMUL_SQR2DOT_EXEC 253
   [`sum_s208:int64`; `sum_s211:int64`; `sum_s216:int64`; `sum_s218:int64`;
    `sum_s223:int64`; `sum_s225:int64`]
   [`sum_s230:int64`; `sum_s232:int64`; `sum_s237:int64`; `sum_s239:int64`;
    `sum_s244:int64`; `sum_s246:int64`]
   `sum_s251:int64` false);;

let P384_JSCALARMUL_SQR2DOT_CALL = time prove
 (`!z x y u a b c pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 224),232))
            [(word pc,LENGTH p384_jscalarmul_sqr2dot_mc);
             (x,8 * 6); (y,8 * 6); (u,8 * 6)] /\
        ALL (nonoverlapping (z,8 * 6))
            [(word pc,LENGTH p384_jscalarmul_sqr2dot_mc);
             (word_sub stackpointer (word 224),232)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_sqr2dot_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y; u] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b /\
                  bignum_from_memory (u,6) s = c)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = (a EXP 2 + 2 * (b * c)) MOD p_384)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 224),224)])`,
  X86_PROMOTE_RETURN_STACK_TAC p384_jscalarmul_sqr2dot_mc P384_JSCALARMUL_SQR2DOT_CORE
    `[RBX; RBP; R12; R13; R14; R15]` 224);;

(* ------------------------------------------------------------------------- *)
(* The local routine dot: z = (a * b + c * d) MOD p_384 for a, b, c, d       *)
(* < 2^384. The core, from just after the frame setup (the pushes and sub    *)
(* rsp, 176) to just after the stores of the result: c * d (the rows of      *)
(* bignum_mul_p384) stored in the frame, the rows of a * b with the low half *)
(* of c * d added in the first row, the high half added, and the reduction.  *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmul_dot_goal =
  subst [mk_small_numeral jsm_len_dot,`len:num`;
         mk_small_numeral (jsm_len_dot - 18),`endoff:num`]
 `!z x y u v a b c d pc stackpointer.
        ALL (nonoverlapping (stackpointer,176))
            [(word pc,len); (x,8 * 6); (y,8 * 6);
             (u,8 * 6); (v,8 * 6); (z,8 * 6)] /\
        nonoverlapping (word pc,len) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p384_jscalarmul_dot_mc) /\
                  read RIP s = word(pc + 17) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y; u; v] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b /\
                  bignum_from_memory (u,6) s = c /\
                  bignum_from_memory (v,6) s = d)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,6) s = (a * b + c * d) MOD p_384)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(stackpointer,176)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let P384_JSCALARMUL_DOT_CORE = time prove
 (p384_jscalarmul_dot_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `u:int64`; `v:int64`;
    `a:num`; `b:num`; `c:num`; `d:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (y,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "v_" `read (memory :> bytes (v,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "u_" `read (memory :> bytes (u,8 * 6)) s0` THEN

  (*** c * d ***)

  JSM_ACC_IDENTITY_TAC P384_JSCALARMUL_DOT_EXEC (1--129) (1--129) ["c"; "d"]
   `c * d =
    bignum_of_wordlist
     [mullo_s7; sum_s23; sum_s45; sum_s67; sum_s89; sum_s111;
      sum_s115; sum_s118; sum_s121; sum_s124; sum_s127; sum_s129]` THEN

  (*** a * b with the low half of c * d ***)

  X86_STEPS_TAC P384_JSCALARMUL_DOT_EXEC (130--137) THEN
  JSM_ACC_IDENTITY_TAC P384_JSCALARMUL_DOT_EXEC (138--269) (138--269)
   ["a"; "b"]
   `a * b +
    bignum_of_wordlist
     [mullo_s7; sum_s23; sum_s45; sum_s67; sum_s89; sum_s111] =
    bignum_of_wordlist
     [sum_s141; sum_s163; sum_s185; sum_s207; sum_s229; sum_s251;
      sum_s255; sum_s258; sum_s261; sum_s264; sum_s267; sum_s269]` THEN

  (*** The high half of c * d: the 13-word sum ***)

  X86_ACCSTEPS_TAC P384_JSCALARMUL_DOT_EXEC ((270--275) @ [277]) (270--278) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `a * b +
    bignum_of_wordlist
     [mullo_s7; sum_s23; sum_s45; sum_s67; sum_s89; sum_s111;
      sum_s115; sum_s118; sum_s121; sum_s124; sum_s127; sum_s129] =
    bignum_of_wordlist
     [sum_s141; sum_s163; sum_s185; sum_s207; sum_s229; sum_s251;
      sum_s270; sum_s271; sum_s272; sum_s273; sum_s274; sum_s275;
      word(bitval carry_s275)]`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `a * b +
      bignum_of_wordlist
       [mullo_s7; sum_s23; sum_s45; sum_s67; sum_s89; sum_s111;
        sum_s115; sum_s118; sum_s121; sum_s124; sum_s127; sum_s129] =
      (a * b +
       bignum_of_wordlist
        [mullo_s7; sum_s23; sum_s45; sum_s67; sum_s89; sum_s111]) +
      2 EXP 384 *
      bignum_of_wordlist
       [sum_s115; sum_s118; sum_s121; sum_s124; sum_s127; sum_s129]`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_binop `(+):num->num->num` (lhs(concl th)) &&
         lhand(lhs(concl th)) = `a * b` then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The reduction ***)

  ASSUME_TAC(ISPEC `carry_s275:bool` jsm_bitval3_lemma) THEN
  JSM_FOLD3_TAC P384_JSCALARMUL_DOT_EXEC 278
   [`sum_s141:int64`; `sum_s163:int64`; `sum_s185:int64`; `sum_s207:int64`;
    `sum_s229:int64`; `sum_s251:int64`]
   [`sum_s270:int64`; `sum_s271:int64`; `sum_s272:int64`; `sum_s273:int64`;
    `sum_s274:int64`; `sum_s275:int64`]
   `word(bitval carry_s275):int64` false);;

let P384_JSCALARMUL_DOT_CALL = time prove
 (`!z x y u v a b c d pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 224),232))
            [(word pc,LENGTH p384_jscalarmul_dot_mc);
             (x,8 * 6); (y,8 * 6); (u,8 * 6); (v,8 * 6)] /\
        ALL (nonoverlapping (z,8 * 6))
            [(word pc,LENGTH p384_jscalarmul_dot_mc);
             (word_sub stackpointer (word 224),232)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_dot_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y; u; v] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b /\
                  bignum_from_memory (u,6) s = c /\
                  bignum_from_memory (v,6) s = d)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = (a * b + c * d) MOD p_384)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 224),224)])`,
  X86_PROMOTE_RETURN_STACK_TAC p384_jscalarmul_dot_mc P384_JSCALARMUL_DOT_CORE
    `[RBX; RBP; R12; R13; R14; R15]` 224);;

(* ------------------------------------------------------------------------- *)
(* The local routine dotsq: z = (a * b + c^2) MOD p_384 for a, b, c < 2^384: *)
(* c^2 (the square of bignum_sqr_p384) stored in the frame, the rows of      *)
(* a * b with the low half of c^2 added in the first row, the high half      *)
(* added, and the reduction.                                                 *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmul_dotsq_goal =
  subst [mk_small_numeral jsm_len_dotsq,`len:num`;
         mk_small_numeral (jsm_len_dotsq - 18),`endoff:num`]
 `!z x y u a b c pc stackpointer.
        ALL (nonoverlapping (stackpointer,176))
            [(word pc,len); (x,8 * 6); (y,8 * 6); (u,8 * 6); (z,8 * 6)] /\
        nonoverlapping (word pc,len) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p384_jscalarmul_dotsq_mc) /\
                  read RIP s = word(pc + 17) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y; u] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b /\
                  bignum_from_memory (u,6) s = c)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,6) s = (a * b + c EXP 2) MOD p_384)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(stackpointer,176)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let P384_JSCALARMUL_DOTSQ_CORE = time prove
 (p384_jscalarmul_dotsq_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `u:int64`;
    `a:num`; `b:num`; `c:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (y,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "u_" `read (memory :> bytes (u,8 * 6)) s0` THEN

  (*** c^2 ***)

  JSM_ACC_IDENTITY_TAC P384_JSCALARMUL_DOTSQ_EXEC (1--97) (1--97) ["c"]
   `c EXP 2 =
    bignum_of_wordlist
     [mullo_s58; sum_s61; sum_s66; sum_s68; sum_s73; sum_s75;
      sum_s80; sum_s82; sum_s87; sum_s89; sum_s94; sum_s97]` THEN

  (*** a * b with the low half of c^2 ***)

  X86_STEPS_TAC P384_JSCALARMUL_DOTSQ_EXEC (98--105) THEN
  JSM_ACC_IDENTITY_TAC P384_JSCALARMUL_DOTSQ_EXEC (106--237) (106--237)
   ["a"; "b"]
   `a * b +
    bignum_of_wordlist
     [mullo_s58; sum_s61; sum_s66; sum_s68; sum_s73; sum_s75] =
    bignum_of_wordlist
     [sum_s109; sum_s131; sum_s153; sum_s175; sum_s197; sum_s219;
      sum_s223; sum_s226; sum_s229; sum_s232; sum_s235; sum_s237]` THEN

  (*** The high half of c^2: the 13-word sum ***)

  X86_ACCSTEPS_TAC P384_JSCALARMUL_DOTSQ_EXEC ((238--243) @ [245]) (238--246) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `a * b +
    bignum_of_wordlist
     [mullo_s58; sum_s61; sum_s66; sum_s68; sum_s73; sum_s75;
      sum_s80; sum_s82; sum_s87; sum_s89; sum_s94; sum_s97] =
    bignum_of_wordlist
     [sum_s109; sum_s131; sum_s153; sum_s175; sum_s197; sum_s219;
      sum_s238; sum_s239; sum_s240; sum_s241; sum_s242; sum_s243;
      word(bitval carry_s243)]`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `a * b +
      bignum_of_wordlist
       [mullo_s58; sum_s61; sum_s66; sum_s68; sum_s73; sum_s75;
        sum_s80; sum_s82; sum_s87; sum_s89; sum_s94; sum_s97] =
      (a * b +
       bignum_of_wordlist
        [mullo_s58; sum_s61; sum_s66; sum_s68; sum_s73; sum_s75]) +
      2 EXP 384 *
      bignum_of_wordlist
       [sum_s80; sum_s82; sum_s87; sum_s89; sum_s94; sum_s97]`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_binop `(+):num->num->num` (lhs(concl th)) &&
         lhand(lhs(concl th)) = `a * b` then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The reduction ***)

  ASSUME_TAC(ISPEC `carry_s243:bool` jsm_bitval3_lemma) THEN
  JSM_FOLD3_TAC P384_JSCALARMUL_DOTSQ_EXEC 246
   [`sum_s109:int64`; `sum_s131:int64`; `sum_s153:int64`; `sum_s175:int64`;
    `sum_s197:int64`; `sum_s219:int64`]
   [`sum_s238:int64`; `sum_s239:int64`; `sum_s240:int64`; `sum_s241:int64`;
    `sum_s242:int64`; `sum_s243:int64`]
   `word(bitval carry_s243):int64` false);;

let P384_JSCALARMUL_DOTSQ_CALL = time prove
 (`!z x y u a b c pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 224),232))
            [(word pc,LENGTH p384_jscalarmul_dotsq_mc);
             (x,8 * 6); (y,8 * 6); (u,8 * 6)] /\
        ALL (nonoverlapping (z,8 * 6))
            [(word pc,LENGTH p384_jscalarmul_dotsq_mc);
             (word_sub stackpointer (word 224),232)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_dotsq_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y; u] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b /\
                  bignum_from_memory (u,6) s = c)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = (a * b + c EXP 2) MOD p_384)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 224),224)])`,
  X86_PROMOTE_RETURN_STACK_TAC p384_jscalarmul_dotsq_mc P384_JSCALARMUL_DOTSQ_CORE
    `[RBX; RBP; R12; R13; R14; R15]` 224);;

(* ------------------------------------------------------------------------- *)
(* The calls of the local field routines in the call-sequence routines       *)
(* (conj, table, start, dbltan, dbl, madd, end): each call is a few lea/mov  *)
(* instructions and a call, then the callee's theorem (X86_SUBROUTINE_SIM_TAC),*)
(* then the output slot is named and its node fact (&v = p384_jsm_<op> args, *)
(* the form JSM_LET_MATCH uses) and its bound are added (after C4A's         *)
(* C4_CALL_TAC in the proof of p384_jscalarmulbase).                         *)
(* ------------------------------------------------------------------------- *)

(* Sharpened (SIMD-free frame) subroutine theorems of the callees. *)

let JSM_SHARP_STACK noibtth (tmc,coreth,stk,regs) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_STACK_TAC tmc coreth regs stk);;

let JSM_SHARP_NOSTACK noibtth (tmc,coreth) =
  X86_SIMD_SHARPEN_RULE noibtth (X86_PROMOTE_RETURN_NOSTACK_TAC tmc coreth);;

let jsm_all6 = `[RBX; RBP; R12; R13; R14; R15]`;;

let JSM_MUL_TH = JSM_SHARP_STACK BIGNUM_MUL_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_mul_p384_tmc, BIGNUM_MUL_P384_CORRECT, 96, jsm_all6);;
let JSM_SQR_TH = JSM_SHARP_STACK BIGNUM_SQR_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_sqr_p384_tmc, BIGNUM_SQR_P384_CORRECT, 96, jsm_all6);;
let JSM_ADD_TH = JSM_SHARP_NOSTACK BIGNUM_ADD_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_add_p384_tmc, BIGNUM_ADD_P384_CORRECT);;
let JSM_SUB_TH = JSM_SHARP_NOSTACK BIGNUM_SUB_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_sub_p384_tmc, BIGNUM_SUB_P384_CORRECT);;
let JSM_NEG_TH = JSM_SHARP_NOSTACK BIGNUM_NEG_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_neg_p384_tmc, BIGNUM_NEG_P384_CORRECT);;
let JSM_HALF_TH = JSM_SHARP_NOSTACK BIGNUM_HALF_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_half_p384_tmc, BIGNUM_HALF_P384_CORRECT);;
let JSM_TRIPLE_TH = JSM_SHARP_STACK BIGNUM_TRIPLE_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_triple_p384_tmc, BIGNUM_TRIPLE_P384_CORRECT, 8, `[RBX]`);;
let JSM_OPTNEG_TH = JSM_SHARP_NOSTACK BIGNUM_OPTNEG_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_optneg_p384_tmc, BIGNUM_OPTNEG_P384_CORRECT);;
let JSM_DOT_TH = JSM_SHARP_STACK P384_JSCALARMUL_DOT_CALL
  (p384_jscalarmul_dot_mc, P384_JSCALARMUL_DOT_CORE, 224, jsm_all6);;
let JSM_DOTSQ_TH = JSM_SHARP_STACK P384_JSCALARMUL_DOTSQ_CALL
  (p384_jscalarmul_dotsq_mc, P384_JSCALARMUL_DOTSQ_CORE, 224, jsm_all6);;
let JSM_SQR2DOT_TH = JSM_SHARP_STACK P384_JSCALARMUL_SQR2DOT_CALL
  (p384_jscalarmul_sqr2dot_mc, P384_JSCALARMUL_SQR2DOT_CORE, 224, jsm_all6);;
let JSM_SQRPLUS_TH = JSM_SHARP_STACK P384_JSCALARMUL_SQRPLUS_CALL
  (p384_jscalarmul_sqrplus_mc, P384_JSCALARMUL_SQRPLUS_CORE, 224, jsm_all6);;
let JSM_NEGSQR_TH = JSM_SHARP_STACK P384_JSCALARMUL_NEGSQR_CALL
  (p384_jscalarmul_negsqr_mc, P384_JSCALARMUL_NEGSQR_CORE, 104, jsm_all6);;
let JSM_LAZYADD_TH = JSM_SHARP_STACK P384_JSCALARMUL_LAZYADD_CALL
  (p384_jscalarmul_lazyadd_mc, P384_JSCALARMUL_LAZYADD_CORE, 8, `[RBX]`);;

(* For each operation: the callee offset in the routines blob, its code, its
   theorem, the number of pointer arguments (including the output) and the
   stack it uses below the return address. *)

let jsm_callee op =
  match op with
    "mul" -> jsm_rel_mul,bignum_mul_p384_tmc,JSM_MUL_TH,3
  | "sqr" -> jsm_rel_sqr,bignum_sqr_p384_tmc,JSM_SQR_TH,2
  | "add" -> jsm_rel_add,bignum_add_p384_tmc,JSM_ADD_TH,3
  | "sub" -> jsm_rel_sub,bignum_sub_p384_tmc,JSM_SUB_TH,3
  | "neg" -> jsm_rel_neg,bignum_neg_p384_tmc,JSM_NEG_TH,2
  | "half" -> jsm_rel_half,bignum_half_p384_tmc,JSM_HALF_TH,2
  | "triple" -> jsm_rel_triple,bignum_triple_p384_tmc,JSM_TRIPLE_TH,2
  | "dot" -> jsm_rel_dot,p384_jscalarmul_dot_mc,JSM_DOT_TH,5
  | "dotsq" -> jsm_rel_dotsq,p384_jscalarmul_dotsq_mc,JSM_DOTSQ_TH,4
  | "sqr2dot" -> jsm_rel_sqr2dot,p384_jscalarmul_sqr2dot_mc,JSM_SQR2DOT_TH,4
  | "sqrplus" -> jsm_rel_sqrplus,p384_jscalarmul_sqrplus_mc,JSM_SQRPLUS_TH,3
  | "negsqr" -> jsm_rel_negsqr,p384_jscalarmul_negsqr_mc,JSM_NEGSQR_TH,2
  | "lazyadd" -> jsm_rel_lazyadd,p384_jscalarmul_lazyadd_mc,JSM_LAZYADD_TH,3
  | "optneg" -> jsm_rel_optneg,bignum_optneg_p384_tmc,JSM_OPTNEG_TH,3
  | _ -> failwith "jsm_callee";;

let jsm_ilist op off =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  let rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                             r),`s:x86state`) in
  let mem r = subst [rd r,`a:int64`] `read(memory :> bytes(a,8 * 6)) s` in
  let tail = [pcoff; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] in
  if op = "optneg" then [rd `RDI`; rd `RSI`; rd `RDX`; mem `RDX`] @ tail else
  let regs = [`RDI`; `RSI`; `RDX`; `RCX`; `R8`] in
  let _,_,_,nargs = jsm_callee op in
  let rs = map rd (fst(chop_list nargs regs)) in
  let ms = map mem (tl(fst(chop_list nargs regs))) in
  rs @ ms @ tail;;

(* The number of the current state, from the RIP assumption. *)

let jsm_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* The node-fact lemmas. *)

let JSM_INVERSE_MOD_2 =
  let lemma = prove
   (`inverse_mod p_384 2 = (p_384 + 1) DIV 2`,
    REWRITE_TAC[p_384] THEN CONV_TAC(LAND_CONV INVERSE_MOD_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV) in
  prove
   (`!n. (inverse_mod p_384 2 * n) MOD p_384 =
         (n * ((p_384 + 1) DIV 2)) MOD p_384`,
    GEN_TAC THEN REWRITE_TAC[lemma] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN REFL_TAC);;

let JSM_MOD_P384_LT = prove
 (`!x. x MOD p_384 < p_384`,
  REWRITE_TAC[MOD_LT_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let JSM_REM_P384_LT = prove
 (`!x v. &v = x rem &p_384 ==> v < p_384`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_REM THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV);;

(* &(p - n MOD p) and &((p - n) MOD p) and the lazy sum in int form *)

let JSM_NEGSQR_INT = prove
 (`!x. &(p_384 - x MOD p_384):int = &p_384 - &(x MOD p_384)`,
  GEN_TAC THEN MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN
  MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[JSM_MOD_P384_LT]);;

let JSM_NEG_INT = prove
 (`!n. n <= p_384 ==> &((p_384 - n) MOD p_384):int = (&p_384 - &n) rem &p_384`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB]);;

let JSM_LAZYADD_INT = prove
 (`!m n. &(if m + n < 2 EXP 384 then m + n else (m + n) - p_384):int =
         if (&m + &n:int) < &2 pow 384 then &m + &n else &m + &n - &p_384`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `a + b - c:int = (a + b) - c`] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[p_384] THEN ARITH_TAC);;

let jsm_op_def op =
  match op with
    "mul" -> p384_jsm_mul | "sqr" -> p384_jsm_sqr | "add" -> p384_jsm_add
  | "sub" -> p384_jsm_sub | "neg" -> p384_jsm_neg | "half" -> p384_jsm_half
  | "triple" -> p384_jsm_triple | "dot" -> p384_jsm_dot
  | "dotsq" -> p384_jsm_dotsq | "sqr2dot" -> p384_jsm_sqr2dot
  | "sqrplus" -> p384_jsm_sqrplus | "negsqr" -> p384_jsm_negsqr
  | "lazyadd" -> p384_jsm_lazyadd | _ -> failwith "jsm_op_def";;

let JSM_NODE_RULE op =
  let rewr = GEN_REWRITE_RULE (RAND_CONV o TOP_DEPTH_CONV)
   [GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
    GSYM INT_OF_NUM_POW]
  and fold = GEN_REWRITE_RULE RAND_CONV [GSYM(jsm_op_def op)] in
  fun th ->
    let l,r = dest_eq(concl th) in
    if type_of l = `:int` then fold th else
    let th1 = AP_TERM `(&):num->int` (CONV_RULE(RAND_CONV
                (TRY_CONV(REWR_CONV JSM_INVERSE_MOD_2))) th) in
    let th2 = CONV_RULE(RAND_CONV(TRY_CONV(REWR_CONV JSM_NEGSQR_INT ORELSEC
                                           REWR_CONV JSM_LAZYADD_INT))) th1 in
    fold(rewr th2);;

(* One call: the call instruction of the operation op at the current state
   n (its argument setup already stepped), the callee's theorem, then the
   output named vname with its node fact and bounds. *)

let JSM_RES_BOUNDS op th =
  let c = concl th in
  if op = "lazyadd" then [] else
  if op = "negsqr" then
    [REWRITE_RULE[GSYM th]
      (ARITH_RULE(subst [rand(rand c),`x:num`] `p_384 - x <= p_384`))] else
  let lt = if op = "sub" then MATCH_MP JSM_REM_P384_LT th
           else REWRITE_RULE[GSYM th] (SPEC (lhand(rand c)) JSM_MOD_P384_LT) in
  [lt; MATCH_MP LT_IMP_LE lt];;

let jsm_reg_value r n asl =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let tm = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                           r),sv) in
  rand(concl(snd(find (fun (_,th) -> let c = concl th in
                                     is_eq c && lhand c = tm) asl)));;

let JSM_CALL_TAC exec routines_mc op vname (asl,w) =
  let n = jsm_state_num (asl,w) in
  let off,submc,subth,nargs = jsm_callee op in
  let m = n + 2 in
  let sv = mk_var("s"^string_of_int m,`:x86state`) in
  let za = jsm_reg_value `RDI` n asl in
  let is_res t =
    is_eq t &&
    let r = if is_comb(lhand t) && rator(lhand t) = `(&):num->int`
            then rand(lhand t) else lhand t in
    (match r with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                  Comb(Const("bytes",_),a))),s) ->
         s = sv && (try fst(dest_pair a) = za with Failure _ -> false)
     | _ -> false) &&
    not(is_var(rand t)) && not(is_const(rand t)) in
  let ABBREV_RES_TAC (asl,w) =
    let t = find is_res (map (concl o snd) asl) in
    let rd = if type_of(lhand t) = `:int` then rand(lhand t) else lhand t in
    let v = mk_var(vname,`:num`) in
    (ABBREV_TAC(mk_eq(v,rd)) THEN
     FIRST_X_ASSUM(fun th ->
       let c = concl th in
       if is_eq c && (lhand c = v || lhand c = mk_comb(`(&):num->int`,v))
          && not(is_var(rand c))
       then let nth =
              if op <> "neg" then JSM_NODE_RULE op th else
              let x = rand(lhand(rand c)) in
              let bnd = mk_comb(mk_comb(`(<=):num->num->bool`,x),`p_384`) in
              let bth = snd(find (fun (_,a) -> concl a = bnd) asl) in
              JSM_NODE_RULE op (TRANS (AP_TERM `(&):num->int` th)
                                  (MP (SPEC x JSM_NEG_INT) bth)) in
            ASSUME_TAC(GSYM nth) THEN
            MAP_EVERY ASSUME_TAC (JSM_RES_BOUNDS op th)
       else failwith "JSM_CALL_TAC: result")) (asl,w) in
  (X86_STEPS_TAC exec [n+1] THEN
   X86_SUBROUTINE_SIM_TAC (routines_mc,exec,off,submc,subth)
     (jsm_ilist op off) m THEN
   ABBREV_RES_TAC) (asl,w);;

(* The node facts among the assumptions, for JSM_LET_MATCH. *)

let jsm_node_facts asl =
  filter (fun th ->
    let c = concl th in
    is_eq c && type_of(lhand c) = `:int` &&
    (match strip_comb(lhand c) with
       Const(n,_),_ -> String.length n > 9 && String.sub n 0 9 = "p384_jsm_"
     | _ -> false)) (map snd asl);;

let jsm_tuple_list tm =
  let rec dest tm = try let l,r = dest_pair tm in l::dest r with _ -> [tm] in
  dest tm;;

let jsm_ints = map (fun v -> mk_comb(`(&):num->int`,mk_var(v,`:num`)));;

(* ------------------------------------------------------------------------- *)
(* The let-chain matching engine JSM_LET_MATCH (a copy of COMB_LET_MATCH of  *)
(* x86/proofs/utils/p384_comb4_common.ml for the operations p384_jsm_<op>).  *)
(* JSM_LET_MATCH def args facts, for def a let-chain definition (|- !... .   *)
(* f x1 .. xn = let ... in (...)), args the n actual int arguments in the    *)
(* order of x1 .. xn and facts a list of theorems among which the node facts *)
(* |- t = p384_jsm_<op> a1 .. (other theorems are ignored), proves           *)
(*   facts' |- f args = (t_1, ..., t_m)                                      *)
(* where t_i are the value terms of the outputs. One pass over the chain: a  *)
(* fact for each binding x = e is found by a keyed lookup (operator and      *)
(* operand names), retried modulo the equalities the facts imply.            *)
(* ------------------------------------------------------------------------- *)

let p384_jsm_glue_ops =
  ["p384_jsm_add"; "p384_jsm_sub"; "p384_jsm_neg"; "p384_jsm_mul";
   "p384_jsm_sqr"; "p384_jsm_half"; "p384_jsm_triple"; "p384_jsm_dot";
   "p384_jsm_dotsq"; "p384_jsm_sqr2dot"; "p384_jsm_sqrplus";
   "p384_jsm_negsqr"; "p384_jsm_lazyadd"; "p384_jsm_conjxp";
   "p384_jsm_conjnp"; "p384_jsm_conjxm"; "p384_jsm_conjnm"];;

let p384_jsm_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) p384_jsm_glue_ops;;

(* lookup keys: operator and operand names (&v, &c, &numeral), else a hash *)

let p384_jsm_atom_key tm =
  match tm with
    Comb(Const("int_of_num",_),Var(s,_)) -> s
  | Comb(Const("int_of_num",_),Const(s,_)) -> s
  | Comb(Const("int_of_num",_),t) when is_numeral t ->
      string_of_num(dest_numeral t)
  | Var(s,_) -> "'" ^ s
  | _ -> "#" ^ string_of_int(Hashtbl.hash_param 40 400 tm);;

let p384_jsm_op_key tm =
  let f, xs = strip_comb tm in
  String.concat " " (fst(dest_const f) :: map p384_jsm_atom_key xs);;

(* the node facts |- l = e (e an operation application) among ths *)

let p384_jsm_node_facts ths =
  let one th acc =
    let c = concl th in
    if not (is_eq c) then acc else
    let l, r = dest_eq c in
    if p384_jsm_is_opapp r && not (p384_jsm_is_opapp l) then th :: acc
    else if p384_jsm_is_opapp l && not (p384_jsm_is_opapp r) then
      SYM th :: acc
    else acc in
  itlist one (itlist (fun th acc -> CONJUNCTS th @ acc) ths []) [];;

(* |- e0 = e for applications of the same operator whose operands are equal  *)
(* by the class proofs of find (find t = (rep, |- t = rep))                  *)

let p384_jsm_op_congr find e0 e =
  let f0, xs0 = strip_comb e0 and f, xs = strip_comb e in
  if f0 <> f || length xs0 <> length xs then failwith "p384_jsm_op_congr"
  else
    let eqs = map2 (fun x0 x ->
        if x0 = x then REFL x else
        let r0, p0 = find x0 and r, p = find x in
        if r0 <> r then failwith "p384_jsm_op_congr" else TRANS p0 (SYM p))
      xs0 xs in
    rev_itlist (fun eq acc -> MK_COMB(acc, eq)) eqs (REFL f);;

let p384_jsm_canon find e =
  let f, xs = strip_comb e in f, map (fun x -> fst(find x)) xs;;

(* congruence closure of the facts (l, e, |- l = e): returns find and the    *)
(* table canonical right-hand side -> fact                                   *)

let p384_jsm_closure facts =
  let uf = Hashtbl.create 64 in
  let find t = try Hashtbl.find uf t with Not_found -> (t, REFL t) in
  let changed = ref true and tbl = ref (Hashtbl.create 1) in
  while !changed do
    changed := false;
    let t = Hashtbl.create 64 in
    List.iter (fun ((l, e, th) as fe) ->
        let k = p384_jsm_canon find e in
        try let (l0, e0, th0) = Hashtbl.find t k in
            let rl, pl = find l and rl0, pl0 = find l0 in
            if rl <> rl0 then begin
              (* rl = l = e = e0 = l0 = rl0 *)
              let eq = p384_jsm_op_congr find e e0 in
              let rr = TRANS (SYM pl)
                        (TRANS th (TRANS eq (TRANS (SYM th0) pl0))) in
              let ms = Hashtbl.fold (fun u (r, pu) acc ->
                  if r = rl then (u, pu) :: acc else acc) uf [] in
              List.iter (fun (u, pu) ->
                  Hashtbl.replace uf u (rl0, TRANS pu rr)) ms;
              Hashtbl.replace uf rl (rl0, rr);
              changed := true
            end
        with Not_found -> Hashtbl.add t k fe)
      facts;
    tbl := t
  done;
  find, !tbl;;

(* number of lookups that needed the congruence closure (for diagnostics) *)

let p384_jsm_glue_fallbacks = ref 0;;

let JSM_LET_MATCH =
  let pth = LET_DEF and qth = LET_END_DEF in
  fun def args facts ->
    (* the quantifier order of a definition is not its argument order *)
    let dth = SPEC_ALL def in
    let vs = snd(strip_comb(lhs(concl dth))) in
    if length vs <> length args then
      failwith ("JSM_LET_MATCH: the definition takes " ^
                string_of_int (length vs) ^ " arguments, not " ^
                string_of_int (length args)) else
    let th0 = try INST (zip args vs) dth with Failure _ ->
      failwith "JSM_LET_MATCH: arguments do not fit the definition" in
    let facts = p384_jsm_node_facts facts in
    let tbl = Hashtbl.create 97 in
    List.iter (fun th -> let e = rand(concl th) in
                 Hashtbl.add tbl (p384_jsm_op_key e) (e, th)) (rev facts);
    let cl = lazy (p384_jsm_closure
                    (map (fun th -> let l, e = dest_eq(concl th) in l, e, th)
                         facts)) in
    let lookup x e =
      try snd(find (fun (e', _) -> e' = e)
                   (Hashtbl.find_all tbl (p384_jsm_op_key e)))
      with Failure _ | Not_found ->
      try let find, ctbl = Lazy.force cl in
          let (_, e0, th0) = Hashtbl.find ctbl (p384_jsm_canon find e) in
          let th = TRANS th0 (p384_jsm_op_congr find e0 e) in
          (incr p384_jsm_glue_fallbacks; th)
      with Failure _ | Not_found ->
        failwith ("JSM_LET_MATCH: no node fact for binding " ^
                  fst(dest_var x) ^ " = " ^ string_of_term e) in
    let rec walk th =
      match rand(concl th) with
        Comb(Comb(Const("LET",_),(Abs(x,Comb(Const("LET_END",_),_)) as g)),e)
        as tm ->
          let fth = lookup x e in
          let l = lhs(concl fth) in
          let th1 = AP_TERM (rator tm) (SYM fth) in
          let th2 = ISPECL [g; l] pth in
          let th3 = BETA_CONV (rand(concl th2)) in
          let th4 = ISPEC (rand(rand(concl th3))) qth in
          walk (TRANS th (TRANS th1 (TRANS th2 (TRANS th3 th4))))
      | _ -> th in
    walk th0;;

(* generated by gen/mkacts.py: the actions of the call-sequence routines *)

type jsmact =
  Jsteps of int
| Jcall of string * string
| Jconj of string * string * string * string
| Jsub of string
| Jtac of tactic;;

let jsm_acts_conj =
 [Jsteps 18;
  Jcall("add","ct");
  Jsteps 3;
  Jcall("sub","cs0");
  Jsteps 3;
  Jcall("mul","cs1");
  Jsteps 2;
  Jcall("sqr","cq1");
  Jsteps 3;
  Jcall("sub","cx1");
  Jsteps 3;
  Jcall("sub","cd1");
  Jsteps 3;
  Jcall("add","ce1");
  Jsteps 3;
  Jcall("mul","cm1");
  Jsteps 3;
  Jcall("sub","cn1");
  Jsteps 3;
  Jcall("add","cw0");
  Jsteps 3;
  Jcall("mul","cs2");
  Jsteps 2;
  Jcall("sqr","cq2");
  Jsteps 3;
  Jcall("sub","cx2");
  Jsteps 3;
  Jcall("sub","cd2");
  Jsteps 3;
  Jcall("add","ce2");
  Jsteps 3;
  Jcall("mul","cm2");
  Jsteps 3;
  Jcall("add","cn2");
  Jsteps 8];;

let jsm_acts_start =
 [Jsteps 39;
  Jcall("sqr","ssf");
  Jsteps 3;
  Jcall("sub","ssa");
  Jsteps 3;
  Jcall("add","ssb");
  Jsteps 3;
  Jcall("mul","sst");
  Jsteps 2;
  Jcall("triple","ssL");
  Jsteps 2;
  Jcall("negsqr","ssG");
  Jsteps 5];;

let jsm_acts_dbltan =
 [Jsteps 6;
  Jcall("mul","dv");
  Jsteps 3;
  Jcall("sqrplus","dX");
  Jsteps 3;
  Jcall("lazyadd","dD");
  Jsteps 3;
  Jcall("mul","dZ");
  Jsteps 4;
  Jcall("sqr2dot","dN");
  Jsteps 4;
  Jcall("dotsq","dL");
  Jsteps 2;
  Jcall("negsqr","dG");
  Jsteps 3];;

let jsm_acts_dbl =
 [Jsteps 6;
  Jcall("mul","dv");
  Jsteps 3;
  Jcall("sqrplus","dX");
  Jsteps 3;
  Jcall("lazyadd","dD");
  Jsteps 3;
  Jcall("mul","dZ");
  Jsteps 4;
  Jcall("sqr2dot","dN");
  Jsteps 3];;

let jsm_acts_madd =
 [Jsteps 9;
  Jcall("sqr","mzz");
  Jsteps 3;
  Jcall("mul","mt1");
  Jsteps 3;
  Jcall("sub","mh");
  Jsteps 3;
  Jcall("mul","mzzz");
  Jsteps 2;
  Jcall("sqr","mhh");
  Jsteps 3;
  Jcall("mul","mt2");
  Jsteps 3;
  Jcall("sub","mr");
  Jsteps 2;
  Jcall("half","mR");
  Jsteps 3;
  Jcall("mul","mV");
  Jsteps 3;
  Jcall("mul","mJ");
  Jsteps 2;
  Jcall("sqr","mt3");
  Jsteps 3;
  Jcall("sub","mX1");
  Jsteps 3;
  Jcall("sub","mX2");
  Jsteps 3;
  Jcall("sub","mX");
  Jsteps 3;
  Jcall("sub","mw");
  Jsteps 3;
  Jcall("sub","mvv");
  Jsteps 3;
  Jcall("mul","mZ");
  Jsteps 5;
  Jcall("dot","mN");
  Jsteps 5;
  Jcall("dot","mL");
  Jsteps 2;
  Jcall("negsqr","mG");
  Jsteps 5];;

let jsm_acts_end =
 [Jsteps 12;
  Jcall("mul","zo");
  Jsteps 2;
  Jcall("half","t");
  Jsteps 4;
  Jcall("optneg","yo");
  Jsteps 18];;

let jsm_acts_table =
 [Jsteps 17;
  Jcall("sqr","tz2");
  Jsteps 3;
  Jcall("mul","tu");
  Jsteps 2;
  Jcall("sqr","tz4");
  Jsteps 2;
  Jcall("sqr","txx");
  Jsteps 2;
  Jcall("sqr","tg");
  Jsteps 3;
  Jcall("sub","tl0");
  Jsteps 2;
  Jcall("triple","tl");
  Jsteps 3;
  Jcall("mul","tb");
  Jsteps 2;
  Jcall("sqr","tll");
  Jsteps 3;
  Jcall("sub","tX0");
  Jsteps 3;
  Jcall("sub","tX");
  Jsteps 3;
  Jcall("sub","tm");
  Jsteps 3;
  Jcall("sub","th");
  Jsteps 3;
  Jcall("mul","tlm");
  Jsteps 2;
  Jcall("sqr","th2");
  Jsteps 2;
  Jcall("sqr","tgg");
  Jsteps 3;
  Jcall("mul","tx1a");
  Jsteps 3;
  Jcall("sub","ts");
  Jsteps 2;
  Jcall("sqr","tss");
  Jsteps 3;
  Jcall("mul","th3");
  Jsteps 3;
  Jcall("sub","tA0");
  Jsteps 3;
  Jcall("sub","tA1");
  Jsteps 3;
  Jcall("sub","tXa");
  Jsteps 3;
  Jcall("add","ts2");
  Jsteps 3;
  Jcall("sub","tda");
  Jsteps 3;
  Jcall("mul","tn1a");
  Jsteps 3;
  Jcall("mul","tsd");
  Jsteps 3;
  Jcall("add","tNa");
  Jsteps 3;
  Jcall("sub","tea");
  Jsteps 5;
  Jcall("dot","tLa");
  Jsteps 2;
  Jcall("sqr","tg0");
  Jsteps 3;
  Jcall("mul","tb0");
  Jsteps 2;
  Jcall("sqr","tq0");
  Jsteps 3;
  Jcall("sub","tXb0");
  Jsteps 3;
  Jcall("sub","tX1");
  Jsteps 3;
  Jcall("sub","tD0");
  Jsteps 4;
  Jcall("sqr2dot","tN1");
  Jsteps 4;
  Jcall("dotsq","tL1");
  Jsteps 2;
  Jcall("sqr","tg1");
  Jsteps 3;
  Jcall("mul","tb1");
  Jsteps 2;
  Jcall("sqr","tq1");
  Jsteps 3;
  Jcall("sub","tXb1");
  Jsteps 3;
  Jcall("sub","tX2");
  Jsteps 3;
  Jcall("add","tLL1");
  Jsteps 3;
  Jcall("sub","tD1");
  Jsteps 3;
  Jcall("mul","tLD1");
  Jsteps 2;
  Jcall("sqr","tgg1");
  Jsteps 3;
  Jcall("add","tN2");
  Jsteps 4;
  Jcall("dotsq","tL2");
  Jsteps 2;
  Jcall("sqr","tg2");
  Jsteps 3;
  Jcall("mul","tb2");
  Jsteps 2;
  Jcall("sqr","tq2");
  Jsteps 3;
  Jcall("mul","tq");
  Jsteps 3;
  Jcall("sub","tXb2");
  Jsteps 3;
  Jcall("sub","tX3");
  Jsteps 3;
  Jcall("sub","tD2");
  Jsteps 4;
  Jcall("sqr2dot","tN3");
  Jsteps 2;
  Jcall("sqr","tqq");
  Jsteps 3;
  Jcall("mul","te1");
  Jsteps 3;
  Jcall("mul","te3");
  Jsteps 3;
  Jcall("mul","tmm");
  Jsteps 3;
  Jcall("sub","tH1");
  Jsteps 3;
  Jcall("sub","tH2");
  Jsteps 3;
  Jcall("sub","tH3");
  Jsteps 3;
  Jcall("mul","taa");
  Jsteps 3;
  Jcall("mul","tvv");
  Jsteps 3;
  Jcall("mul","tf0");
  Jsteps 3;
  Jcall("mul","tqqq");
  Jsteps 3;
  Jcall("add","tf");
  Jsteps 2;
  Jcall("sqr","tff");
  Jsteps 3;
  Jcall("mul","tu1");
  Jsteps 3;
  Jcall("mul","tfff");
  Jsteps 3;
  Jcall("mul","tx1b");
  Jsteps 3;
  Jcall("mul","tn1b");
  Jsteps 3;
  Jcall("mul","tc6");
  Jsteps 3;
  Jcall("mul","tl1");
  Jsteps 8;
  Jconj("tx7b","tn7b","tx5b","tn5b");
  Jsteps 3;
  Jcall("mul","tu3a");
  Jsteps 2;
  Jcall("neg","tu3");
  Jsteps 3;
  Jcall("mul","tx3b");
  Jsteps 3;
  Jcall("mul","tn3b");
  Jsteps 3;
  Jcall("mul","tc12");
  Jsteps 3;
  Jcall("mul","tl2");
  Jsteps 3;
  Jcall("mul","tl3");
  Jsteps 2;
  Jcall("neg","tu12");
  Jsteps 8;
  Jconj("tx13b","tn13b","tx11b","tn11b");
  Jsteps 8;
  Jconj("tx15b","tn15b","tx9b","tn9b");
  Jsteps 3;
  Jcall("mul","tr0");
  Jsteps 2;
  Jcall("sqr","tg3");
  Jsteps 3;
  Jcall("mul","tb3");
  Jsteps 3;
  Jcall("add","tr");
  Jsteps 2;
  Jcall("sqr","trr");
  Jsteps 3;
  Jcall("mul","te24");
  Jsteps 4;
  Jcall("dotsq","tL3");
  Jsteps 3;
  Jcall("sub","td0");
  Jsteps 3;
  Jcall("sub","td1");
  Jsteps 3;
  Jcall("mul","ta1");
  Jsteps 2;
  Jcall("sqr","tq3");
  Jsteps 3;
  Jcall("sub","td2");
  Jsteps 3;
  Jcall("mul","ta2");
  Jsteps 3;
  Jcall("sub","tXb3");
  Jsteps 3;
  Jcall("sub","tX4");
  Jsteps 3;
  Jcall("mul","te48");
  Jsteps 3;
  Jcall("sub","td3");
  Jsteps 3;
  Jcall("mul","ta3");
  Jsteps 3;
  Jcall("sub","td4");
  Jsteps 3;
  Jcall("mul","ta4");
  Jsteps 3;
  Jcall("sub","td5");
  Jsteps 3;
  Jcall("sub","td10");
  Jsteps 3;
  Jcall("sub","td11");
  Jsteps 3;
  Jcall("mul","ta5");
  Jsteps 3;
  Jcall("mul","tbs10");
  Jsteps 3;
  Jcall("sub","td6");
  Jsteps 3;
  Jcall("sub","td9");
  Jsteps 3;
  Jcall("mul","ta6");
  Jsteps 3;
  Jcall("mul","tbs9");
  Jsteps 3;
  Jcall("sub","td7");
  Jsteps 3;
  Jcall("sub","td8");
  Jsteps 3;
  Jcall("mul","ta7");
  Jsteps 3;
  Jcall("mul","tbs8");
  Jsteps 3;
  Jcall("mul","ta8");
  Jsteps 3;
  Jcall("mul","tbs7");
  Jsteps 3;
  Jcall("mul","ta9");
  Jsteps 3;
  Jcall("mul","tbs6");
  Jsteps 3;
  Jcall("mul","ta10");
  Jsteps 3;
  Jcall("mul","tbs5");
  Jsteps 3;
  Jcall("mul","ta11");
  Jsteps 3;
  Jcall("mul","tbs4");
  Jsteps 3;
  Jcall("add","tg3f");
  Jsteps 3;
  Jcall("mul","tbs3");
  Jsteps 2;
  Jcall("sqr","tg3ff");
  Jsteps 3;
  Jcall("add","tLL3");
  Jsteps 3;
  Jcall("sub","tD3");
  Jsteps 3;
  Jcall("mul","tLD3");
  Jsteps 2;
  Jcall("sqr","tgg3");
  Jsteps 3;
  Jcall("mul","trrr");
  Jsteps 3;
  Jcall("mul","tg3fff");
  Jsteps 3;
  Jcall("mul","tbs2");
  Jsteps 3;
  Jcall("add","tN4");
  Jsteps 3;
  Jcall("mul","tu48a");
  Jsteps 3;
  Jcall("mul","tu24");
  Jsteps 3;
  Jcall("mul","tc24");
  Jsteps 3;
  Jcall("mul","tc48");
  Jsteps 3;
  Jcall("mul","tx1");
  Jsteps 3;
  Jcall("mul","tn1");
  Jsteps 3;
  Jcall("mul","tx3");
  Jsteps 3;
  Jcall("mul","tn3");
  Jsteps 3;
  Jcall("mul","tx5");
  Jsteps 3;
  Jcall("mul","tn5");
  Jsteps 3;
  Jcall("mul","tx7");
  Jsteps 3;
  Jcall("mul","tn7");
  Jsteps 3;
  Jcall("mul","tx9");
  Jsteps 3;
  Jcall("mul","tn9");
  Jsteps 3;
  Jcall("mul","tx11");
  Jsteps 3;
  Jcall("mul","tn11");
  Jsteps 3;
  Jcall("mul","tx13");
  Jsteps 3;
  Jcall("mul","tn13");
  Jsteps 3;
  Jcall("mul","tx15");
  Jsteps 3;
  Jcall("mul","tn15");
  Jsteps 3;
  Jcall("mul","tk10");
  Jsteps 3;
  Jcall("mul","tk9");
  Jsteps 3;
  Jcall("mul","tk8");
  Jsteps 3;
  Jcall("mul","tk7");
  Jsteps 3;
  Jcall("mul","tk6");
  Jsteps 3;
  Jcall("mul","tk5");
  Jsteps 3;
  Jcall("mul","tk4");
  Jsteps 3;
  Jcall("mul","tk3");
  Jsteps 3;
  Jcall("mul","tk2");
  Jsteps 3;
  Jcall("mul","tk1");
  Jsteps 3;
  Jcall("mul","tbs1");
  Jsteps 2;
  Jcall("neg","tu48");
  Jsteps 8;
  Jconj("tx63","tn63","tx33","tn33");
  Jsteps 8;
  Jconj("tx61","tn61","tx35","tn35");
  Jsteps 8;
  Jconj("tx59","tn59","tx37","tn37");
  Jsteps 8;
  Jconj("tx57","tn57","tx39","tn39");
  Jsteps 8;
  Jconj("tx55","tn55","tx41","tn41");
  Jsteps 8;
  Jconj("tx53","tn53","tx43","tn43");
  Jsteps 8;
  Jconj("tx51","tn51","tx45","tn45");
  Jsteps 8;
  Jconj("tx49","tn49","tx47","tn47");
  Jsteps 8;
  Jconj("tx31","tn31","tx17","tn17");
  Jsteps 8;
  Jconj("tx29","tn29","tx19","tn19");
  Jsteps 8;
  Jconj("tx27","tn27","tx21","tn21");
  Jsteps 8;
  Jconj("tx25","tn25","tx23","tn23");
  Jsteps 3;
  Jcall("mul","tF1");
  Jsteps 3;
  Jcall("mul","tF2");
  Jsteps 3;
  Jcall("mul","tF3");
  Jsteps 3;
  Jcall("mul","tF4");
  Jsteps 3;
  Jcall("mul","tF");
  Jsteps 6];;

let jsm_acts_window =
 [Jsteps 8;
  Jsub "dbltan";
  Jsteps 1;
  Jsub "dbltan";
  Jsteps 1;
  Jsub "dbltan";
  Jsteps 1;
  Jsub "dbltan";
  Jsteps 1;
  Jsub "dbltan";
  Jsteps 1;
  Jsub "dbl";
  Jsteps 3;
  Jcall("optneg","ne");
  Jsteps 3;
  Jsub "madd";
  Jsteps 5];;

(* ------------------------------------------------------------------------- *)
(* The call-sequence routines conj, start, dbltan, dbl and madd, on the      *)
(* routines blob. Each pushes some of rbx, rbp, r12 .. r15, allocates its    *)
(* frame of temporaries, calls the local field operations and returns; the   *)
(* outputs are the let-chains of the specification (JSM_LET_MATCH on the     *)
(* node facts of the calls). The actions (instructions stepped one by one,   *)
(* calls with their output names) are generated from the code (acts.ml).     *)
(* The stack below the return address: the pushes, the frame and the        *)
(* deepest callee (dot, dotsq, sqr2dot, sqrplus: 232 bytes with its return   *)
(* address; negsqr: 112; mul, sqr: 104; triple, lazyadd: 16).                *)
(* ------------------------------------------------------------------------- *)

let jsm_chain_subst depth off tm =
  subst [mk_small_numeral depth,`d:num`; mk_small_numeral (depth + 8),`d8:num`;
         mk_small_numeral off,`off:num`] tm;;

let JSM_STEPS_TAC exec k =
  W(fun (asl,w) -> let n = jsm_state_num (asl,w) in
    X86_STEPS_TAC exec ((n+1)--(n+k)));;

(* ------------------------------------------------------------------------- *)
(* The calls of conj from the table (a routine of the same blob): the eight  *)
(* lea instructions are stepped by Jsteps, then the call; the four outputs   *)
(* are named and their node facts &v = p384_jsm_conj?? args added.          *)
(* ------------------------------------------------------------------------- *)

let jsm_conj_ilist =
  let rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                             r),`s:x86state`) in
  let mem r = subst [rd r,`a:int64`] `read(memory :> bytes(a,8 * 6)) s` in
  map rd [`RDI`;`RSI`;`RDX`;`RCX`;`R8`;`R9`;`R10`;`R11`] @
  map mem [`RDX`;`RCX`;`R8`;`R9`;`R10`;`R11`] @
  [`pc:num`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let JSM_CONJ_PROJ_RULE =
  let defs = [p384_jsm_conjxp; p384_jsm_conjnp; p384_jsm_conjxm; p384_jsm_conjnm] in
  fun th ->
    let l = lhs(concl th) in
    let f,args = strip_comb l in
    map (fun d ->
      let c = fst(strip_comb(lhs(snd(strip_forall(concl d))))) in
      REWRITE_CONV[d; o_THM; th; FST; SND] (list_mk_comb(c,args))) defs;;

let jsm_conj_thm = ref TRUTH;;

let JSM_CONJ_CALL_TAC exec mc names (asl,w) =
  let n = jsm_state_num (asl,w) in
  let m = n + 2 in
  let sv = mk_var("s"^string_of_int m,`:x86state`) in
  let is_conj t =
    is_eq t && (try fst(dest_const(fst(strip_comb(lhs t)))) = "p384_jsm_conj"
                with Failure _ -> false) in
  let NAME_TAC (asl,w) =
    let t = find is_conj (map (concl o snd) asl) in
    let outs = jsm_tuple_list(rhs t) in
    let rds = map rand outs in
    (MAP_EVERY (fun (v,rd) -> ABBREV_TAC(mk_eq(mk_var(v,`:num`),rd)))
       (zip names rds) THEN
     FIRST_X_ASSUM(fun th ->
       if is_conj(concl th) then
         MAP_EVERY ASSUME_TAC (JSM_CONJ_PROJ_RULE th)
       else failwith "JSM_CONJ_CALL_TAC")) (asl,w) in
  ignore sv;
  (X86_STEPS_TAC exec [n+1] THEN
   X86_SUBROUTINE_SIM_TAC (mc,exec,0,mc,!jsm_conj_thm)
     jsm_conj_ilist m THEN
   NAME_TAC) (asl,w);;

let JSM_ACTION_TAC exec mc act =
  match act with
    Jsteps k -> JSM_STEPS_TAC exec k
  | Jcall(op,v) -> JSM_CALL_TAC exec mc op v
  | Jconj(a,b,c,d) -> JSM_CONJ_CALL_TAC exec mc [a;b;c;d]
  | Jtac tac -> tac
  | _ -> failwith "JSM_ACTION_TAC";;

(* The proof: the variables, the frame, the actions and the final tactic. *)

let JSM_CHAIN_ROUTINE_TAC vars depth acts finaltac =
  let exec = P384_JSCALARMUL_ROUTINES_EXEC
  and mc = p384_jscalarmul_routines_mc in
  MAP_EVERY X_GEN_TAC vars THEN
  WORD_FORALL_OFFSET_TAC depth THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (JSM_ACTION_TAC exec mc) acts THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  finaltac;;

let JSM_CHAIN_FINAL_TAC def args =
  W(fun (asl,w) ->
    ACCEPT_TAC(JSM_LET_MATCH def (jsm_ints args) (jsm_node_facts asl)));;

(* ------------------------------------------------------------------------- *)
(* conj: rdi = C + Q (x, 2y), rsi = C - Q, rdx = u, rcx = v, r8 = k, r9 = xc, *)
(* r10 = xq, r11 = nq.                                                       *)
(* ------------------------------------------------------------------------- *)

let jsm_conj_depth = 48 + 216 + 104;;

let p384_jscalarmul_conj_goal = jsm_chain_subst jsm_conj_depth jsm_rel_conj
 `!op om pu pv pk pxc pxq pnq u v k xc xq nq pc.
     !stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (op,96); (om,96);
          (pu,48); (pv,48); (pk,48); (pxc,48); (pxq,48); (pnq,48)] /\
     ALL (nonoverlapping (op,96))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (om,96);
          (pu,48); (pv,48); (pk,48); (pxc,48); (pxq,48); (pnq,48)] /\
     ALL (nonoverlapping (om,96))
         [(word pc,LENGTH p384_jscalarmul_routines_mc);
          (pu,48); (pv,48); (pk,48); (pxc,48); (pxq,48); (pnq,48)] /\
     u < p_384 /\ v < p_384 /\ xc < p_384 /\ xq < p_384 /\ nq < p_384
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [op; om; pu; pv; pk; pxc] s /\
               read R10 s = pxq /\ read R11 s = pnq /\
               bignum_from_memory (pu,6) s = u /\
               bignum_from_memory (pv,6) s = v /\
               bignum_from_memory (pk,6) s = k /\
               bignum_from_memory (pxc,6) s = xc /\
               bignum_from_memory (pxq,6) s = xq /\
               bignum_from_memory (pnq,6) s = nq)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               p384_jsm_conj (&u) (&v) (&k) (&xc) (&xq) (&nq) =
               (&(bignum_from_memory (op,6) s),
                &(bignum_from_memory (word_add op (word 48),6) s),
                &(bignum_from_memory (om,6) s),
                &(bignum_from_memory (word_add om (word 48),6) s)) /\
               bignum_from_memory (op,6) s < p_384 /\
               bignum_from_memory (word_add op (word 48),6) s < p_384 /\
               bignum_from_memory (om,6) s < p_384 /\
               bignum_from_memory (word_add om (word 48),6) s < p_384)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(op,96); memory :> bytes(om,96);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

(* ------------------------------------------------------------------------- *)
(* dbltan and dbl: the state (X, N, Z, L, G) at rdi, in place (dbl writes    *)
(* only X, N, Z).                                                            *)
(* ------------------------------------------------------------------------- *)

let jsm_dbltan_depth = 8 + 96 + 232;;
let jsm_dbl_depth = 8 + 96 + 232;;

let jsm_dbl_goal tan =
  let post =
    if tan then
     "p384_jsm_dbltan (&x) (&n) (&z) (&l) (&g) =\n\
      (&(bignum_from_memory (st,6) s),\n\
       &(bignum_from_memory (word_add st (word 48),6) s),\n\
       &(bignum_from_memory (word_add st (word 96),6) s),\n\
       &(bignum_from_memory (word_add st (word 144),6) s),\n\
       &(bignum_from_memory (word_add st (word 192),6) s)) /\\\n\
      bignum_from_memory (st,6) s < p_384 /\\\n\
      bignum_from_memory (word_add st (word 48),6) s < p_384 /\\\n\
      bignum_from_memory (word_add st (word 96),6) s < p_384 /\\\n\
      bignum_from_memory (word_add st (word 144),6) s < p_384 /\\\n\
      bignum_from_memory (word_add st (word 192),6) s <= p_384"
    else
     "p384_jsm_dbl (&x) (&n) (&z) (&l) (&g) =\n\
      (&(bignum_from_memory (st,6) s),\n\
       &(bignum_from_memory (word_add st (word 48),6) s),\n\
       &(bignum_from_memory (word_add st (word 96),6) s)) /\\\n\
      bignum_from_memory (st,6) s < p_384 /\\\n\
      bignum_from_memory (word_add st (word 48),6) s < p_384 /\\\n\
      bignum_from_memory (word_add st (word 96),6) s < p_384" in
  jsm_chain_subst jsm_dbltan_depth
   (if tan then jsm_rel_dbltan else jsm_rel_dbl)
   (parse_term
   ("!st x n z l g pc stackpointer returnaddress.\n\
       ALL (nonoverlapping (word_sub stackpointer (word d),d8))\n\
           [(word pc,LENGTH p384_jscalarmul_routines_mc); (st,240)] /\\\n\
       nonoverlapping (st,240) (word pc,LENGTH p384_jscalarmul_routines_mc)\n\
       ==> ensures x86\n\
            (\\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\\\n\
                 read RIP s = word(pc + off) /\\\n\
                 read RSP s = stackpointer /\\\n\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\\\n\
                 C_ARGUMENTS [st] s /\\\n\
                 bignum_from_memory (st,6) s = x /\\\n\
                 bignum_from_memory (word_add st (word 48),6) s = n /\\\n\
                 bignum_from_memory (word_add st (word 96),6) s = z /\\\n\
                 bignum_from_memory (word_add st (word 144),6) s = l /\\\n\
                 bignum_from_memory (word_add st (word 192),6) s = g)\n\
            (\\s. read RIP s = returnaddress /\\\n\
                 read RSP s = word_add stackpointer (word 8) /\\\n\
                 " ^ post ^ ")\n\
            (MAYCHANGE [RSP] ,,\n\
             MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,\n\
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,\n\
             MAYCHANGE [memory :> bytes(st,240);\n\
                        memory :> bytes(word_sub stackpointer (word d),d)])"));;

let p384_jscalarmul_dbltan_goal = jsm_dbl_goal true;;
let p384_jscalarmul_dbl_goal = jsm_dbl_goal false;;

(* ------------------------------------------------------------------------- *)
(* madd: the state at rdi (X, N, Z in, the state X, N, Z, L, G out), the     *)
(* entry x at rsi and its 2y at rdx.                                         *)
(* ------------------------------------------------------------------------- *)

let jsm_madd_depth = 24 + 336 + 232;;

let p384_jscalarmul_madd_goal = jsm_chain_subst jsm_madd_depth jsm_rel_madd
 `!st pxe pne x n z xe ne pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (st,240);
          (pxe,48); (pne,48)] /\
     ALL (nonoverlapping (st,240))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pxe,48); (pne,48)] /\
     x < p_384 /\ n < p_384
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; pxe; pne] s /\
               bignum_from_memory (st,6) s = x /\
               bignum_from_memory (word_add st (word 48),6) s = n /\
               bignum_from_memory (word_add st (word 96),6) s = z /\
               bignum_from_memory (pxe,6) s = xe /\
               bignum_from_memory (pne,6) s = ne)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               p384_jsm_madd (&x) (&n) (&z) (&xe) (&ne) =
               (&(bignum_from_memory (st,6) s),
                &(bignum_from_memory (word_add st (word 48),6) s),
                &(bignum_from_memory (word_add st (word 96),6) s),
                &(bignum_from_memory (word_add st (word 144),6) s),
                &(bignum_from_memory (word_add st (word 192),6) s)) /\
               bignum_from_memory (st,6) s < p_384 /\
               bignum_from_memory (word_add st (word 48),6) s < p_384 /\
               bignum_from_memory (word_add st (word 96),6) s < p_384 /\
               bignum_from_memory (word_add st (word 144),6) s < p_384 /\
               bignum_from_memory (word_add st (word 192),6) s <= p_384)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,240);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

(* ------------------------------------------------------------------------- *)
(* The proofs.                                                               *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMUL_CONJ = time prove
 (p384_jscalarmul_conj_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`op:int64`; `om:int64`; `pu:int64`; `pv:int64`; `pk:int64`; `pxc:int64`;
    `pxq:int64`; `pnq:int64`; `u:num`; `v:num`; `k:num`; `xc:num`; `xq:num`;
    `nq:num`; `pc:num`]
   jsm_conj_depth jsm_acts_conj
   (JSM_CHAIN_FINAL_TAC p384_jsm_conj ["u";"v";"k";"xc";"xq";"nq"]));;

jsm_conj_thm := P384_JSCALARMUL_CONJ;;

let P384_JSCALARMUL_DBLTAN = time prove
 (p384_jscalarmul_dbltan_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `x:num`; `n:num`; `z:num`; `l:num`; `g:num`; `pc:num`]
   jsm_dbltan_depth jsm_acts_dbltan
   (JSM_CHAIN_FINAL_TAC p384_jsm_dbltan ["x";"n";"z";"l";"g"]));;

let P384_JSCALARMUL_DBL = time prove
 (p384_jscalarmul_dbl_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `x:num`; `n:num`; `z:num`; `l:num`; `g:num`; `pc:num`]
   jsm_dbl_depth jsm_acts_dbl
   (JSM_CHAIN_FINAL_TAC p384_jsm_dbl ["x";"n";"z";"l";"g"]));;

let P384_JSCALARMUL_MADD = time prove
 (p384_jscalarmul_madd_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `pxe:int64`; `pne:int64`; `x:num`; `n:num`; `z:num`;
    `xe:num`; `ne:num`; `pc:num`]
   jsm_madd_depth jsm_acts_madd
   (JSM_CHAIN_FINAL_TAC p384_jsm_madd ["x";"n";"z";"xe";"ne"]));;

(* ------------------------------------------------------------------------- *)
(* table: rdi = the table (entry e at + 96 e: x, then 2y at + 48), rsi = the *)
(* input (x, y, z), rdx = 3072 bytes of temporaries, rcx = F.                *)
(* ------------------------------------------------------------------------- *)

let jsm_table_depth = 40 + 376;;

let p384_jscalarmul_table_goal =
  let ent e h = "bignum_from_memory (word_add tab (word " ^
                string_of_int(96 * e + 48 * h) ^ "),6) s" in
  let outs = String.concat ",\n                "
   ((flat(map (fun e -> ["&(" ^ ent e 0 ^ ")"; "&(" ^ ent e 1 ^ ")"]) (0--31))) @
    ["&(bignum_from_memory (fp,6) s)"]) in
  let bnds = String.concat " /\\\n               "
   (flat(map (fun e -> [ent e 0 ^ " < p_384"; ent e 1 ^ " < p_384"]) (0--31))) in
  jsm_chain_subst jsm_table_depth jsm_rel_table (parse_term
  ("!tab pt tmp fp x y z pc stackpointer returnaddress.\n\
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))\n\
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (tab,3072);\n\
          (pt,144); (tmp,3072); (fp,48)] /\\\n\
     ALL (nonoverlapping (tab,3072))\n\
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pt,144);\n\
          (tmp,3072); (fp,48)] /\\\n\
     ALL (nonoverlapping (tmp,3072))\n\
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pt,144); (fp,48)] /\\\n\
     ALL (nonoverlapping (fp,48))\n\
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pt,144)]\n\
     ==> ensures x86\n\
          (\\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\\\n\
               read RIP s = word(pc + off) /\\\n\
               read RSP s = stackpointer /\\\n\
               read (memory :> bytes64 stackpointer) s = returnaddress /\\\n\
               C_ARGUMENTS [tab; pt; tmp; fp] s /\\\n\
               bignum_from_memory (pt,6) s = x /\\\n\
               bignum_from_memory (word_add pt (word 48),6) s = y /\\\n\
               bignum_from_memory (word_add pt (word 96),6) s = z)\n\
          (\\s. read RIP s = returnaddress /\\\n\
               read RSP s = word_add stackpointer (word 8) /\\\n\
               p384_jsm_table (&x) (&y) (&z) =\n\
               (" ^ outs ^ ") /\\\n               " ^ bnds ^ ")\n\
          (MAYCHANGE [RSP] ,,\n\
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,\n\
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,\n\
           MAYCHANGE [memory :> bytes(tab,3072); memory :> bytes(tmp,3072);\n\
                      memory :> bytes(fp,48);\n\
                      memory :> bytes(word_sub stackpointer (word d),d)])"));;

(* The value of a 6-word read at the current state, from the stores (and the
   digitized inputs) among the assumptions: |- read(bytes(a,48)) s_n = v. *)

let JSM_MEMVAL_TAC a v =
  W(fun (asl,w) ->
    let n = jsm_state_num (asl,w) in
    let sv = mk_var("s"^string_of_int n,`:x86state`) in
    let tm = mk_eq(subst [a,`a:int64`; sv,`s:x86state`]
                     `read (memory :> bytes (a,8 * 6)) s`,v) in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC]);;

(* The table: after the prologue and the stores of the constant 2. *)

let P384_JSCALARMUL_TABLE = time prove
 (p384_jscalarmul_table_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`tab:int64`; `pt:int64`; `tmp:int64`; `fp:int64`;
    `x:num`; `y:num`; `z:num`; `pc:num`]
   jsm_table_depth
   (match jsm_acts_table with
      Jsteps k :: rest ->
        Jsteps k :: Jtac(JSM_MEMVAL_TAC `word_add tmp (word 3024):int64` `2`) ::
        rest
    | _ -> failwith "table actions")
   (JSM_CHAIN_FINAL_TAC p384_jsm_table ["x";"y";"z"]));;

(* ------------------------------------------------------------------------- *)
(* start: rdi = the state, rsi = the entry (x, then 2y at + 48), rdx = F.    *)
(* The state becomes (x, 2y, 1, L, G) with (L, G) = p384_jsm_start x 2y F.   *)
(* ------------------------------------------------------------------------- *)

let jsm_start_depth = 24 + 192 + 112;;

let p384_jscalarmul_start_goal = jsm_chain_subst jsm_start_depth jsm_rel_start
 `!st pe pf xe ne f pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (st,240); (pe,96);
          (pf,48)] /\
     ALL (nonoverlapping (st,240))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pe,96); (pf,48)] /\
     xe < p_384
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; pe; pf] s /\
               bignum_from_memory (pe,6) s = xe /\
               bignum_from_memory (word_add pe (word 48),6) s = ne /\
               bignum_from_memory (pf,6) s = f)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               bignum_from_memory (st,6) s = xe /\
               bignum_from_memory (word_add st (word 48),6) s = ne /\
               bignum_from_memory (word_add st (word 96),6) s = 1 /\
               p384_jsm_start (&xe) (&ne) (&f) =
               (&(bignum_from_memory (word_add st (word 144),6) s),
                &(bignum_from_memory (word_add st (word 192),6) s)) /\
               bignum_from_memory (word_add st (word 144),6) s < p_384 /\
               bignum_from_memory (word_add st (word 192),6) s <= p_384)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,240);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let P384_JSCALARMUL_START = time prove
 (p384_jscalarmul_start_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `pe:int64`; `pf:int64`; `xe:num`; `ne:num`; `f:num`;
    `pc:num`]
   jsm_start_depth
   (Jtac(BIGNUM_DIGITIZE_TAC "xe_" `read (memory :> bytes (pe,8 * 6)) s0` THEN
         BIGNUM_DIGITIZE_TAC "ne_"
          `read (memory :> bytes (word_add pe (word 48),8 * 6)) s0`) ::
    (match jsm_acts_start with
       Jsteps k :: rest ->
         Jsteps k ::
         Jtac(JSM_MEMVAL_TAC `st:int64` `xe:num` THEN
              JSM_MEMVAL_TAC `word_add st (word 48):int64` `ne:num` THEN
              JSM_MEMVAL_TAC `word_add st (word 96):int64` `1`) :: rest
     | _ -> failwith "start actions"))
   (JSM_CHAIN_FINAL_TAC p384_jsm_start ["xe";"ne";"f"]));;

(* ------------------------------------------------------------------------- *)
(* end: rdi = res, rsi = the state, rdx = F, rcx = NEGM: res = (X, Y, Z F)   *)
(* with Y = N / 2, negated unless NEGM is all ones.                          *)
(* ------------------------------------------------------------------------- *)

(* A call whose result is left as the callee states it (for optneg). *)

let JSM_RAWCALL_TAC exec routines_mc op (asl,w) =
  let n = jsm_state_num (asl,w) in
  let off,submc,subth,nargs = jsm_callee op in
  (X86_STEPS_TAC exec [n+1] THEN
   X86_SUBROUTINE_SIM_TAC (routines_mc,exec,off,submc,subth)
     (jsm_ilist op off) (n+2)) (asl,w);;

let jsm_end_depth = 32 + 56 + 104;;

let p384_jscalarmul_end_goal = jsm_chain_subst jsm_end_depth jsm_rel_end
 `!res st pf negm x n z f pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (res,144); (st,240);
          (pf,48)] /\
     ALL (nonoverlapping (res,144))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (st,240); (pf,48)] /\
     n < p_384
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [res; st; pf; negm] s /\
               bignum_from_memory (st,6) s = x /\
               bignum_from_memory (word_add st (word 48),6) s = n /\
               bignum_from_memory (word_add st (word 96),6) s = z /\
               bignum_from_memory (pf,6) s = f)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               bignum_from_memory (res,6) s = x /\
               &(bignum_from_memory (word_add res (word 48),6) s) =
               (if negm = word 18446744073709551615
                then p384_jsm_half (&n)
                else p384_jsm_neg (p384_jsm_half (&n))) /\
               &(bignum_from_memory (word_add res (word 96),6) s) =
               p384_jsm_mul (&z) (&f) /\
               bignum_from_memory (word_add res (word 48),6) s < p_384 /\
               bignum_from_memory (word_add res (word 96),6) s < p_384)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let JSM_WORD_NOT_EQ_0 = prove
 (`!w:int64. word_not w = word 0 <=> w = word 18446744073709551615`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `word_not:int64->int64`) THEN
    REWRITE_TAC[WORD_NOT_NOT] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC WORD_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV]);;

let P384_JSCALARMUL_END = time prove
 (p384_jscalarmul_end_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`res:int64`; `st:int64`; `pf:int64`; `negm:int64`; `x:num`; `n:num`;
    `z:num`; `f:num`; `pc:num`]
   jsm_end_depth
   (Jtac(BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (st,8 * 6)) s0`) ::
    map (fun a -> match a with
                    Jcall("optneg",_) ->
                      Jtac(JSM_RAWCALL_TAC P384_JSCALARMUL_ROUTINES_EXEC
                             p384_jscalarmul_routines_mc "optneg")
                  | _ -> a) jsm_acts_end @
    [Jtac(JSM_MEMVAL_TAC `res:int64` `x:num`)])
   (REWRITE_TAC[JSM_WORD_NOT_EQ_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p384_jsm_neg] THEN
    ASM_SIMP_TAC[LT_IMP_LE; GSYM JSM_NEG_INT; JSM_MOD_P384_LT]));;

(* ------------------------------------------------------------------------- *)
(* window: rdi = the state, rsi = the entry (x, 2y), rdx = 0 or -1: five     *)
(* dbltan, dbl, the entry's 2y negated by optneg if rdx = -1, madd.          *)
(* ------------------------------------------------------------------------- *)





let JSM_OPTNEG_INT = prove
 (`!b ne. ne < p_384
          ==> &(if ~(word_neg(word(bitval b)):int64 = word 0)
                then (p_384 - ne) MOD p_384 else ne) =
              (if b then p384_jsm_neg (&ne) else &ne)`,
  REPEAT STRIP_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[p384_jsm_neg] THEN
  ASM_SIMP_TAC[LT_IMP_LE; GSYM JSM_NEG_INT]);;

(* A call of a routine of the blob whose result is a tuple equation
   f args = (&(read ...), ...): the components are named. *)

let jsm_mem k =
  if k = 0 then `read (memory :> bytes (read RDI s,8 * 6)) s`
  else subst [mk_small_numeral k,`k:num`]
        `read (memory :> bytes (word_add (read RDI s) (word k),8 * 6)) s`;;

let jsm_tail = [`pc:num`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let jsm_state_ilist = [`read RDI s`] @ map jsm_mem [0;48;96;144;192] @ jsm_tail;;

let jsm_madd_ilist =
  [`read RDI s`; `read RSI s`; `read RDX s`] @ map jsm_mem [0;48;96] @
  [`read (memory :> bytes (read RSI s,8 * 6)) s`;
   `read (memory :> bytes (read RDX s,8 * 6)) s`] @ jsm_tail;;

let JSM_BLOBCALL_TAC fname th ilist names (asl,w) =
  let exec = P384_JSCALARMUL_ROUTINES_EXEC
  and mc = p384_jscalarmul_routines_mc in
  let n = jsm_state_num (asl,w) in
  let isres t =
    is_eq t && (try fst(dest_const(fst(strip_comb(lhs t)))) = fname
                with Failure _ -> false) in
  let NAME_TAC (asl,w) =
    let t = find isres (map (concl o snd) asl) in
    let rds = map rand (jsm_tuple_list(rhs t)) in
    MAP_EVERY (fun (v,rd) -> ABBREV_TAC(mk_eq(mk_var(v,`:num`),rd)))
      (zip names rds) (asl,w) in
  (X86_STEPS_TAC exec [n+1] THEN
   X86_SUBROUTINE_SIM_TAC (mc,exec,0,mc,th) ilist (n+2) THEN
   NAME_TAC) (asl,w);;

let jsm_window_depth = 24 + 48 + 600;;

let p384_jscalarmul_window_goal = jsm_chain_subst jsm_window_depth jsm_rel_window
 `!st pe b x n z l g xe ne pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (st,240); (pe,96)] /\
     ALL (nonoverlapping (st,240))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pe,96)] /\
     ne < p_384
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; pe; word_neg(word(bitval b))] s /\
               bignum_from_memory (st,6) s = x /\
               bignum_from_memory (word_add st (word 48),6) s = n /\
               bignum_from_memory (word_add st (word 96),6) s = z /\
               bignum_from_memory (word_add st (word 144),6) s = l /\
               bignum_from_memory (word_add st (word 192),6) s = g /\
               bignum_from_memory (pe,6) s = xe /\
               bignum_from_memory (word_add pe (word 48),6) s = ne)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               jsm_window (&x,&n,&z,&l,&g)
                 (&xe,if b then p384_jsm_neg (&ne) else &ne) =
               (&(bignum_from_memory (st,6) s),
                &(bignum_from_memory (word_add st (word 48),6) s),
                &(bignum_from_memory (word_add st (word 96),6) s),
                &(bignum_from_memory (word_add st (word 144),6) s),
                &(bignum_from_memory (word_add st (word 192),6) s)) /\
               bignum_from_memory (st,6) s < p_384 /\
               bignum_from_memory (word_add st (word 48),6) s < p_384 /\
               bignum_from_memory (word_add st (word 96),6) s < p_384 /\
               bignum_from_memory (word_add st (word 144),6) s < p_384 /\
               bignum_from_memory (word_add st (word 192),6) s <= p_384)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,240);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let P384_JSCALARMUL_WINDOW = time prove
 (p384_jscalarmul_window_goal,
  let dbltan k =
    let nm s = s ^ string_of_int k in
    Jtac(JSM_BLOBCALL_TAC "p384_jsm_dbltan" P384_JSCALARMUL_DBLTAN
           jsm_state_ilist (map nm ["x";"n";"z";"l";"g"])) in
  let acts =
    [Jsteps 8; dbltan 1; Jsteps 1; dbltan 2; Jsteps 1; dbltan 3; Jsteps 1;
     dbltan 4; Jsteps 1; dbltan 5; Jsteps 1;
     Jtac(JSM_BLOBCALL_TAC "p384_jsm_dbl" P384_JSCALARMUL_DBL
            jsm_state_ilist ["x6";"n6";"z6"]);
     Jsteps 3;
     Jtac(JSM_RAWCALL_TAC P384_JSCALARMUL_ROUTINES_EXEC
            p384_jscalarmul_routines_mc "optneg");
     Jsteps 3;
     Jtac(JSM_BLOBCALL_TAC "p384_jsm_madd" P384_JSCALARMUL_MADD
            jsm_madd_ilist ["xo";"no";"zo";"lo";"go"]);
     Jsteps 5] in
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `pe:int64`; `b:bool`; `x:num`; `n:num`; `z:num`; `l:num`;
    `g:num`; `xe:num`; `ne:num`; `pc:num`]
   jsm_window_depth acts
   (ASM_SIMP_TAC[GSYM JSM_OPTNEG_INT] THEN
    REWRITE_TAC[jsm_window; jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jsm_dbl_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jsm_madd_t] THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The routines with loops: windows (the windows of one batch).              *)
(* ------------------------------------------------------------------------- *)




(* The entry of window j of a batch with its sign: negated iff the digit is
   negative (byte >= 128) XOR j is odd. *)


(* The state after the windows k - 1, ..., k - i of a batch. *)


let JSM_READ_BYTES_SUB = prove
 (`!(a:int64) k m N Z s.
        read (memory :> bytes(a,N)) s = Z /\ k + m <= N
        ==> read (memory :> bytes(word_add a (word k),m)) s =
            (Z DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let JSM_READ_BYTES8_SUB = prove
 (`!(a:int64) k N Z s.
        read (memory :> bytes(a,N)) s = Z /\ k + 1 <= N
        ==> read (memory :> bytes8 (word_add a (word k))) s =
            word((Z DIV 2 EXP (8 * k)) MOD 256)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[READ_BYTES_DIV; ARITH_RULE `256 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let jsm_windows_depth = 40 + 680;;

let p384_jscalarmul_windows_goal = jsm_chain_subst jsm_windows_depth jsm_rel_windows
 `!st pa pd k x n z l g E D pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (st,240); (pa,3072);
          (pd,32)] /\
     ALL (nonoverlapping (st,240))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pa,3072); (pd,32)] /\
     0 < k /\ k <= 32 /\
     x < p_384 /\ n < p_384 /\ z < p_384 /\ l < p_384 /\ g <= p_384 /\
     (!j. j < k ==> jsm_ent_n E j < p_384)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; pa; pd; word k] s /\
               bignum_from_memory (st,6) s = x /\
               bignum_from_memory (word_add st (word 48),6) s = n /\
               bignum_from_memory (word_add st (word 96),6) s = z /\
               bignum_from_memory (word_add st (word 144),6) s = l /\
               bignum_from_memory (word_add st (word 192),6) s = g /\
               read (memory :> bytes(pa,3072)) s = E /\
               read (memory :> bytes(pd,32)) s = D)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               jsm_wst (&x,&n,&z,&l,&g) E D k k =
               (&(bignum_from_memory (st,6) s),
                &(bignum_from_memory (word_add st (word 48),6) s),
                &(bignum_from_memory (word_add st (word 96),6) s),
                &(bignum_from_memory (word_add st (word 144),6) s),
                &(bignum_from_memory (word_add st (word 192),6) s)) /\
               bignum_from_memory (st,6) s < p_384 /\
               bignum_from_memory (word_add st (word 48),6) s < p_384 /\
               bignum_from_memory (word_add st (word 96),6) s < p_384 /\
               bignum_from_memory (word_add st (word 144),6) s < p_384 /\
               bignum_from_memory (word_add st (word 192),6) s <= p_384)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,240);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let jsm_windows_inv =
 `\i s. (read RSP s = word_add stackpointer (word 680) /\
         read (memory :> bytes64 (word_add stackpointer (word 720))) s =
         returnaddress /\
         read (memory :> bytes64 (word_add stackpointer (word 712))) s = init_RBX /\
         read (memory :> bytes64 (word_add stackpointer (word 704))) s = init_RBP /\
         read (memory :> bytes64 (word_add stackpointer (word 696))) s = init_R12 /\
         read (memory :> bytes64 (word_add stackpointer (word 688))) s = init_R13 /\
         read R14 s = init_R14 /\ read R15 s = init_R15 /\
         read RBX s = st /\ read RBP s = pa /\ read R12 s = pd /\
         read R13 s = word(k - i) /\
         read (memory :> bytes(pa,3072)) s = E /\
         read (memory :> bytes(pd,32)) s = D /\
         jsm_wst (&x,&n,&z,&l,&g) E D k i =
         (&(read (memory :> bytes (st,8 * 6)) s),
          &(read (memory :> bytes (word_add st (word 48),8 * 6)) s),
          &(read (memory :> bytes (word_add st (word 96),8 * 6)) s),
          &(read (memory :> bytes (word_add st (word 144),8 * 6)) s),
          &(read (memory :> bytes (word_add st (word 192),8 * 6)) s)) /\
         read (memory :> bytes (st,8 * 6)) s < p_384 /\
         read (memory :> bytes (word_add st (word 48),8 * 6)) s < p_384 /\
         read (memory :> bytes (word_add st (word 96),8 * 6)) s < p_384 /\
         read (memory :> bytes (word_add st (word 144),8 * 6)) s < p_384 /\
         read (memory :> bytes (word_add st (word 192),8 * 6)) s <= p_384) /\
        (read ZF s <=> i = k)`;;

let JSM_WORD_SUB1 = prove
 (`!m. 1 <= m ==> word_sub (word m) (word 1):int64 = word(m - 1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[WORD_SUB]);;

let JSM_WIN_ADDR = prove
 (`!j (pa:int64). j < 32
     ==> word_add (word_shl (word_add (word j) (word (2 * val (word j:int64)))) 5) pa =
         word_add pa (word (96 * j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word j:int64) = j` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD; ARITH_RULE `j + 2 * j = 3 * j`] THEN
  REWRITE_TAC[WORD_SHL_WORD; ARITH_RULE `2 EXP 5 * 3 * j = 96 * j`] THEN
  CONV_TAC WORD_RULE);;

let JSM_BIT7_BYTE = prove
 (`!d. d < 256 ==> (bit 7 (word d:byte) <=> 128 <= d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `d DIV 128 = (if 128 <= d then 1 else 0)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[DIV_EQ_0; ARITH_RULE `d < 256 ==> (d DIV 128 = 1 <=> 128 <= d)`] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[DIV_EQ_0] THEN ASM_ARITH_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[ODD; ARITH]]);;

let JSM_BIT0_WORD = prove
 (`!j. bit 0 (word j:int64) <=> ODD j`,
  REWRITE_TAC[BIT_WORD; DIMINDEX_64; EXP; DIV_1] THEN ARITH_TAC);;


(* The mask of the windows loop: the term computed for RDX (with the index
   word jt and the digit byte dt) as word_neg(word(bitval b)). *)

let JSM_WIN_MASK_TAC jt dt (asl,w) =
  let th = snd(find (fun (_,th) -> let c = concl th in
     is_eq c && is_comb(lhs c) && rator(lhs c) = `read RDX`) asl) in
  let t = rhs(concl th) in
  let u = `u:int64` and v = `v:byte` in
  let t' = subst [u,jt; v,dt] t in
  let goal = list_mk_forall([u;v],
    mk_eq(t',`word_neg(word(bitval(~(bit 7 (v:byte) <=> bit 0 (u:int64))))):int64`)) in
  let lem = prove(goal, REPEAT GEN_TAC THEN AP_TERM_TAC THEN BITBLAST_TAC) in
  (RULE_ASSUM_TAC(REWRITE_RULE[SPECL [jt;dt] lem])) (asl,w);;

(* Name the state reads at s0 (so that the simulation carries them). *)

let JSM_ABBREV_STATE_TAC =
  MAP_EVERY (fun (v,k) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      if k = 0 then `read (memory :> bytes (st,8 * 6)) s0`
      else subst [mk_small_numeral k,`k:num`]
        `read (memory :> bytes (word_add st (word k),8 * 6)) s0`)))
   [("x0",0); ("n0",48); ("z0",96); ("l0",144); ("g0",192)];;

let jsm_window_ilist =
  [`read RDI s`; `read RSI s`;
   `~((128 <= jsm_byte D (k - 1 - i)) <=> ODD (k - 1 - i))`] @
  map jsm_mem [0;48;96;144;192] @
  [`read (memory :> bytes (read RSI s,8 * 6)) s`;
   `read (memory :> bytes (word_add (read RSI s) (word 48),8 * 6)) s`] @
  jsm_tail;;

let P384_JSCALARMUL_WINDOWS = time prove
 (p384_jscalarmul_windows_goal,
  let exec = P384_JSCALARMUL_ROUTINES_EXEC
  and mc = p384_jscalarmul_routines_mc in
  let pcoff k = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral k) in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `pa:int64`; `pd:int64`; `k:num`; `x:num`; `n:num`; `z:num`;
    `l:num`; `g:num`; `E:num`; `D:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC jsm_windows_depth THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_WHILE_PUP_TAC `k:num`
   (pcoff(jsm_rel_windows + jsm_loop_windows))
   (pcoff(jsm_rel_windows + jsm_jump_windows)) jsm_windows_inv THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < k ==> ~(k = 0)`] THEN REPEAT CONJ_TAC THENL
   [(*** The prologue ***)
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jsm_wst; SUB_0];

    (*** One window ***)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    JSM_ABBREV_STATE_TAC THEN
    X86_STEPS_TAC exec [1] THEN
    SUBGOAL_THEN `word_sub (word (k - i)) (word 1):int64 = word (k - 1 - i)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ONCE_REWRITE_TAC[ARITH_RULE `k - 1 - i = (k - i) - 1`] THEN
      MATCH_MP_TAC JSM_WORD_SUB1 THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes8
                   (word_add pd (word (1 * val (word (k - 1 - i):int64))))) s1 =
                  word (jsm_byte D (k - 1 - i))` ASSUME_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `(k - 1 - i) MOD 2 EXP 64 = k - 1 - i` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[jsm_byte] THEN MATCH_MP_TAC JSM_READ_BYTES8_SUB THEN
      EXISTS_TAC `32` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec (2--11) THEN
    JSM_WIN_MASK_TAC `word (k - 1 - i):int64` `word (jsm_byte D (k - 1 - i)):byte` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[JSM_BIT0_WORD; MATCH_MP JSM_BIT7_BYTE
      (SPECL [`D:num`; `k - 1 - i`] JSM_BYTE_LT)]) THEN
    SUBGOAL_THEN `k - 1 - i < 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP JSM_WIN_ADDR
      (ASSUME `k - 1 - i < 32`)]) THEN
    SUBGOAL_THEN
     `read (memory :> bytes (word_add pa (word (96 * (k - 1 - i))),8 * 6)) s11 =
      jsm_ent_x E (k - 1 - i) /\
      read (memory :> bytes (word_add (word_add pa (word (96 * (k - 1 - i))))
                                      (word 48),8 * 6)) s11 =
      jsm_ent_n E (k - 1 - i)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`pa:int64`; `96 * (k - 1 - i)`; `8 * 6`; `3072`; `E:num`;
                      `s11:x86state`] JSM_READ_BYTES_SUB);
        MP_TAC(SPECL [`pa:int64`; `96 * (k - 1 - i) + 48`; `8 * 6`; `3072`;
                      `E:num`; `s11:x86state`] JSM_READ_BYTES_SUB)] THEN
      ASM_REWRITE_TAC[] THEN
      (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
      REWRITE_TAC[jsm_ent_x; jsm_ent_n; ARITH_RULE `8 * 8 * 6 = 384`;
                  ARITH_RULE `8 * (96 * j) = 768 * j`;
                  ARITH_RULE `8 * (96 * j + 48) = 768 * j + 384`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes (word_add pa (word (96 * (k - 1 - i) + 48)),8 * 6)) s11 =
      jsm_ent_n E (k - 1 - i)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]; ALL_TAC] THEN
    SUBGOAL_THEN `jsm_ent_n E (k - 1 - i) < p_384` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec [12] THEN
    X86_SUBROUTINE_SIM_TAC (mc,exec,0,mc,P384_JSCALARMUL_WINDOW)
      jsm_window_ilist 13 THEN
    X86_STEPS_TAC exec [14] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ADD1; jsm_wst] THEN ASM_REWRITE_TAC[jsm_wentry] THEN
    REWRITE_TAC[ARITH_RULE `k - SUC i = k - 1 - i`; WORD_AND_REFL] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(k - 1 - i) MOD 2 EXP 64 = k - 1 - i` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];

    (*** The loop back ***)
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN JSM_ABBREV_STATE_TAC THEN
    X86_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The exit ***)
    ENSURES_INIT_TAC "s0" THEN JSM_ABBREV_STATE_TAC THEN
    X86_STEPS_TAC exec (1--7) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* digits: rdi = output (64 bytes), rsi = u (6 words): byte j is             *)
(* jsm_digit_byte (bits 6 j .. 6 j + 5 of u).                                *)
(* ------------------------------------------------------------------------- *)



let JSM_READ_BYTES64_SUB = prove
 (`!(a:int64) k N Z s.
        read (memory :> bytes(a,N)) s = Z /\ k + 8 <= N
        ==> read (memory :> bytes64 (word_add a (word k))) s =
            word((Z DIV 2 EXP (8 * k)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[READ_BYTES_DIV; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let JSM_WORD64_MOD =
  REWRITE_RULE[DIMINDEX_64] (INST_TYPE [`:64`,`:N`] WORD_MOD_SIZE);;

(* The six words of u from the 48 bytes at pu (state sv). *)

let JSM_BLOAD_TAC sv =
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         subst [sv,`s:x86state`] `read (memory :> bytes(pu,8 * 6)) s`
      then
        MP_TAC(MATCH_MP JSM_READ_BYTES64_SUB
           (CONJ th (ARITH_RULE(subst [mk_small_numeral k,`k:num`]
                                       `k + 8 <= 8 * 6`))))
      else NO_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; DIV_1; EXP; JSM_WORD64_MOD] THEN DISCH_TAC)
   [0;8;16;24;32;40];;

let JSM_SHRD6_LEMMA = prove
 (`!B a b c. b = a + 64 /\ c = a + 6
             ==> word_subword (word_join (word (B DIV 2 EXP b):int64)
                                         (word (B DIV 2 EXP a):int64):int128)
                              (6,64):int64 =
                 word(B DIV 2 EXP c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD;
              DIMINDEX_64; DIMINDEX_128; DIV_DIV; GSYM EXP_ADD] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `MIN 64 64 = 64`] THEN
  SUBGOAL_THEN `6 + k < 128` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    SUBGOAL_THEN `(6 + k) - 64 < 64` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let JSM_USHR6_LEMMA = prove
 (`!B a c. B < 2 EXP (a + 64) /\ c = a + 6
           ==> word_ushr (word (B DIV 2 EXP a):int64) 6 = word(B DIV 2 EXP c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_USHR; BIT_WORD; DIMINDEX_64;
              DIV_DIV; GSYM EXP_ADD] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `k + 6 < 64` THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    SUBGOAL_THEN `B DIV 2 EXP ((a + 6) + k) = 0`
     (fun th -> REWRITE_TAC[th; ODD]) THEN
    SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    TRANS_TAC LTE_TRANS `2 EXP (a + 64)` THEN
    ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]);;

let jsm_digits_depth = 16;;

let p384_jscalarmul_digits_goal =
 rhs(concl(GEN_REWRITE_CONV DEPTH_CONV [ADD_0]
 (jsm_chain_subst jsm_digits_depth jsm_rel_digits
 `!out pu u pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (out,64); (pu,48)] /\
     ALL (nonoverlapping (out,64))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pu,48)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; pu] s /\
               bignum_from_memory (pu,6) s = u)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(out,64)) s = jsm_dpre u 64)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,64);
                      memory :> bytes(word_sub stackpointer (word d),d)])`)));;

let jsm_digits_inv =
 `\i s. (u < 2 EXP 384 /\ read RSP s = stackpointer /\
         read (memory :> bytes64 (word_add stackpointer (word 16))) s =
         returnaddress /\
         read (memory :> bytes64 (word_add stackpointer (word 8))) s = init_RBX /\
         read (memory :> bytes64 stackpointer) s = init_RBP /\
         read R12 s = init_R12 /\ read R13 s = init_R13 /\
         read R14 s = init_R14 /\ read R15 s = init_R15 /\
         read RDI s = out /\ read RSI s = word i /\
         read R8 s = word(u DIV 2 EXP (0 + 6 * i)) /\
         read R9 s = word(u DIV 2 EXP (64 + 6 * i)) /\
         read R10 s = word(u DIV 2 EXP (128 + 6 * i)) /\
         read R11 s = word(u DIV 2 EXP (192 + 6 * i)) /\
         read RBX s = word(u DIV 2 EXP (256 + 6 * i)) /\
         read RBP s = word(u DIV 2 EXP (320 + 6 * i)) /\
         read (memory :> bytes(out,i)) s = jsm_dpre u i) /\
        (read ZF s <=> i = 64)`;;

let JSM_BYTE_MOD = REWRITE_RULE[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 256`]
  (INST_TYPE [`:8`,`:N`] WORD_MOD_SIZE);;

(* The stored digit byte (a term in the word wt of the low bits) as
   word(jsm_digit_byte(val wt MOD 64)): by bit-blasting the dependence on the
   low 6 bits only, and the 64 cases. *)

let JSM_DIGIT_BYTE_TAC wt (asl,w) =
  let th = snd(find (fun (_,th) -> let c = concl th in
     is_eq c &&
     (try fst(dest_const(rator(rand(lhand(lhs c))))) = "bytes8"
      with Failure _ -> false) &&
     free_in wt (rhs c)) asl) in
  let t0 = rhs(concl th) in
  let wv = `w:int64` in
  let tw = subst [wv,wt] t0 in
  let nth = REWRITE_CONV[JSM_BYTE_MOD; GSYM word_zx] tw in
  let tw' = rhs(concl nth) in
  let low = prove(mk_forall(wv, mk_eq(tw', subst [`word_and (w:int64) (word 63)`,wv] tw')),
                  GEN_TAC THEN BITBLAST_TAC) in
  let hv = `h:num` in
  let th_h = subst [`word h:int64`,wv] tw' in
  let enum = prove(mk_forall(hv, mk_imp(`h < 64`, mk_eq(th_h, `word(jsm_digit_byte h):byte`))),
                   CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[jsm_digit_byte] THEN
                   CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
                   CONV_TAC WORD_REDUCE_CONV) in
  let res = prove(mk_forall(wv, mk_eq(tw, `word(jsm_digit_byte(val(w:int64) MOD 64)):byte`)),
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [nth] THEN
    GEN_REWRITE_TAC LAND_CONV [low] THEN
    SUBGOAL_THEN `word_and (w:int64) (word 63) = word(val w MOD 64)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`w:int64`; `6`] VAL_WORD_AND_MASK_WORD) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `64` THEN
      REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
      MATCH_MP_TAC enum THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC]) in
  (RULE_ASSUM_TAC(REWRITE_RULE[SPEC wt res])) (asl,w);;



let JSM_MOD64_MOD = prove
 (`!x. (x MOD 2 EXP 64) MOD 64 = x MOD 64`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `64 = 2 EXP 6`; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P384_JSCALARMUL_DIGITS = time prove
 (p384_jscalarmul_digits_goal,
  let exec = P384_JSCALARMUL_ROUTINES_EXEC in
  let pcoff k = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral k) in
  MAP_EVERY X_GEN_TAC [`out:int64`; `pu:int64`; `u:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC jsm_digits_depth THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_WHILE_PUP_TAC `64`
   (pcoff(jsm_rel_digits + jsm_loop_digits))
   (pcoff(jsm_rel_digits + jsm_jump_digits)) jsm_digits_inv THEN
  REWRITE_TAC[ARITH_RULE `~(64 = 0)`] THEN REPEAT CONJ_TAC THENL
   [(*** The loads of u ***)
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `u < 2 EXP 384` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `read (memory :> bytes (pu,8 * 6)) s0 = u`
        then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
      MP_TAC(ISPECL [`pu:int64`; `8 * 6`; `read memory s0`] READ_BYTES_BOUND) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    JSM_BLOAD_TAC `s0:x86state` THEN
    X86_STEPS_TAC exec (1--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jsm_dpre; READ_MEMORY_BYTES_TRIVIAL; MULT_CLAUSES; ADD_CLAUSES;
                EXP; DIV_1] THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** One digit ***)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC exec (1--12) THEN
    JSM_DIGIT_BYTE_TAC `word (u DIV 2 EXP (0 + 6 * i)):int64` THEN
    X86_STEPS_TAC exec (13--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES; ASSUME `val(word i:int64) = i`]) THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE;
      MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
      MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
      MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
      MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
      MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
      MATCH_MP_TAC JSM_USHR6_LEMMA THEN
      CONJ_TAC THENL [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 384` THEN
                      ASM_REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
                      ARITH_TAC; ARITH_TAC];
      REWRITE_TAC[JSM_DIGIT_STEP] THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
      REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[READ_MEMORY_BYTES_BYTES8] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_64; ADD_CLAUSES; JSM_MOD64_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[JSM_DIGIT_BYTE_LT];
      REWRITE_TAC[GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      ASM_CASES_TAC `i = 63` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `(i + 18446744073709551553) MOD 18446744073709551616 =
                    i + 18446744073709551553` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]];

    (*** The loop back ***)
    REPEAT STRIP_TAC THEN X86_SIM_TAC exec (1--1);

    (*** The exit ***)
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Bytes of numbers (limb 8) and of memory regions; the byte planes of the   *)
(* table and the selected entries.                                           *)
(* ------------------------------------------------------------------------- *)




(* Numbers below 2^(8n) are equal if their n bytes are. *)


(* The bytes of a region of memory. *)

let JSM_READ_BYTES_LIMB = prove
 (`!(a:int64) n s i.
     i < n
     ==> limb 8 (read (memory :> bytes(a,n)) s) i =
         val(read (memory :> bytes8 (word_add a (word i))) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[limb; VAL_WORD; DIMINDEX_8; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  REWRITE_TAC[READ_BYTES_MOD_LEN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let JSM_READ_BYTES_BYTEWISE = prove
 (`!(a:int64) n s X.
     X < 2 EXP (8 * n) /\
     (!i. i < n
          ==> read (memory :> bytes8 (word_add a (word i))) s = word(limb 8 X i))
     ==> read (memory :> bytes(a,n)) s = X`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JSM_NUM_LIMB8_EQ THEN
  EXISTS_TAC `n:num` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[JSM_READ_BYTES_LIMB; VAL_WORD; DIMINDEX_8; MOD_LT;
                 LIMB_BOUND]]);;

(* Reads of 16 and 32 bytes inside a region, and their bytes. *)

let JSM_READ_BYTES128_SUB = prove
 (`!(a:int64) k N Z s.
        read (memory :> bytes(a,N)) s = Z /\ k + 16 <= N
        ==> read (memory :> bytes128 (word_add a (word k))) s =
            word((Z DIV 2 EXP (8 * k)) MOD 2 EXP 128)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[READ_BYTES_DIV; ARITH_RULE `128 = 8 * 16`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let JSM_READ_BYTES256_SUB = prove
 (`!(a:int64) k N Z s.
        read (memory :> bytes(a,N)) s = Z /\ k + 32 <= N
        ==> read (memory :> bytes256 (word_add a (word k))) s =
            word((Z DIV 2 EXP (8 * k)) MOD 2 EXP 256)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes256; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[READ_BYTES_DIV; ARITH_RULE `256 = 8 * 32`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let JSM_READ_BYTES128_BYTES8 = prove
 (`!(a:int64) s w r.
     read (memory :> bytes128 a) s = w /\ r < 16
     ==> read (memory :> bytes8 (word_add a (word r))) s =
         word_subword w (8 * r,8)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[word_subword] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`; READ_BYTES_MOD_LEN] THEN
  REWRITE_TAC[GSYM limb] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_SIMP_TAC[JSM_READ_BYTES_LIMB; WORD_VAL]);;

let JSM_WORD_LIMB8 = prove
 (`!(w:N word) k.
     8 * k + 8 <= dimindex(:N)
     ==> word_subword w (8 * k,8):byte = word(limb 8 (val w) k)`,
  REWRITE_TAC[word_subword; limb]);;

(* ------------------------------------------------------------------------- *)
(* The byte planes of a table TA of 32 entries of 96 bytes: plane b (32      *)
(* bytes) is byte b of the entries 0..31; the selection of the entries with  *)
(* the indices of 32 digit bytes D (bits 0..4).                              *)
(* ------------------------------------------------------------------------- *)











(* ------------------------------------------------------------------------- *)
(* The lookups: the byte transpositions transposeP and transposeS (after     *)
(* C4A's transpose of p384_jscalarmulbase), selrows, select and planes.      *)
(* ------------------------------------------------------------------------- *)

let jsm_j16 = new_definition
 `jsm_j16 (f:num->byte) =
    (word_join
      (word_join
        (word_join (word_join (f 15) (f 14):16 word)
                   (word_join (f 13) (f 12):16 word):32 word)
        (word_join (word_join (f 11) (f 10):16 word)
                   (word_join (f 9) (f 8):16 word):32 word):64 word)
      (word_join
        (word_join (word_join (f 7) (f 6):16 word)
                   (word_join (f 5) (f 4):16 word):32 word)
        (word_join (word_join (f 3) (f 2):16 word)
                   (word_join (f 1) (f 0):16 word):32 word):64 word)
     :int128)`;;

let jsm_addr base off =
  if off = 0 then base else "word_add "^base^" (word "^string_of_int off^")";;

let jsm_list pre = "["^String.concat "; " (map (fun r -> pre^string_of_int r) (0--15))^"]";;

(* Symbolic simulation with the SIMD terms normalized after each step. *)

let JSM_SIMD_SIMPLIFY_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV WORD_SUBWORD_AND ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let JSM_SIMD_SIMPLIFY_TAC =
  let x86_simdable =
    can (term_match [] `read X (s:x86state):int256 = whatever`) in
  TRY(FIRST_X_ASSUM
   (ASSUME_TAC o CONV_RULE(RAND_CONV JSM_SIMD_SIMPLIFY_CONV) o
    check (x86_simdable o concl)));;

let JSM_SIMD_STEPS_TAC exec ns =
  MAP_EVERY (fun n -> X86_STEPS_TAC exec [n] THEN JSM_SIMD_SIMPLIFY_TAC) ns;;

(* transposeP: rows r of two 16-byte halves at rsi + 96 r and rsi + 96 r +
   1536; column w (32 bytes) at rdi + 32 w: [bytes w of the low halves |
   bytes w of the high halves]. *)

let p384_jscalarmul_transposeP_goal =
  let inputs = String.concat " /\\\n             "
   (flat(map (fun r ->
     ["read (memory :> bytes128 ("^jsm_addr "src" (96 * r)^")) s = lo"^string_of_int r;
      "read (memory :> bytes128 ("^jsm_addr "src" (96 * r + 1536)^")) s = hi"^string_of_int r])
     (0--15))) in
  let outputs = String.concat " /\\\n             "
   (map (fun w ->
     "read (memory :> bytes256 ("^jsm_addr "dst" (32 * w)^")) s =\n\
             (word_join (jsm_j16 (\\r. word_subword (EL r "^jsm_list "hi"^":int128) ("^
             string_of_int(8 * w)^",8)))\n\
                        (jsm_j16 (\\r. word_subword (EL r "^jsm_list "lo"^":int128) ("^
             string_of_int(8 * w)^",8))):int256)") (0--15)) in
  let chunks = String.concat "; "
   (map (fun w -> "memory :> bytes256 ("^jsm_addr "dst" (32 * w)^")") (0--15)) in
  parse_term(
  "!src dst "^String.concat " " (map (fun r -> "lo"^string_of_int r) (0--15))^" "^
  String.concat " " (map (fun r -> "hi"^string_of_int r) (0--15))^
  " pc stackpointer returnaddress.\n\
   ALL (nonoverlapping (word_sub stackpointer (word 520),528))\n\
       [(word pc,LENGTH p384_jscalarmul_routines_mc); (src,2992); (dst,512)] /\\\n\
   ALL (nonoverlapping (dst,512))\n\
       [(word pc,LENGTH p384_jscalarmul_routines_mc); (src,2992)]\n\
   ==> ensures x86\n\
        (\\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\\\n\
             read RIP s = word(pc + "^string_of_int jsm_rel_transposeP^") /\\\n\
             read RSP s = stackpointer /\\\n\
             read (memory :> bytes64 stackpointer) s = returnaddress /\\\n\
             read RSI s = src /\\ read RDI s = dst /\\\n             "^inputs^")\n\
        (\\s. read RIP s = returnaddress /\\\n\
             read RSP s = word_add stackpointer (word 8) /\\\n             "^outputs^")\n\
        (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX] ,,\n\
         MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM15] ,,\n\
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,\n\
         MAYCHANGE ["^chunks^"] ,,\n\
         MAYCHANGE [memory :> bytes(word_sub stackpointer (word 520),520)])");;

let JSM_TRANSPOSE_TAC rel nsteps vars =
  MAP_EVERY X_GEN_TAC vars THEN
  WORD_FORALL_OFFSET_TAC 520 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P384_JSCALARMUL_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_SIMD_STEPS_TAC P384_JSCALARMUL_ROUTINES_EXEC (1--nsteps) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[jsm_j16] THEN
  CONV_TAC(TOP_DEPTH_CONV(BETA_CONV ORELSEC EL_CONV)) THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST;;

let P384_JSCALARMUL_TRANSPOSEP = time prove
 (p384_jscalarmul_transposeP_goal,
  JSM_TRANSPOSE_TAC jsm_rel_transposeP 216
   ([`src:int64`; `dst:int64`] @
    map (fun r -> mk_var("lo"^string_of_int r,`:int128`)) (0--15) @
    map (fun r -> mk_var("hi"^string_of_int r,`:int128`)) (0--15) @
    [`pc:num`]));;

(* transposeS: rows r of 32 bytes at rsi + 32 r; column c (c < 32, bytes c of
   the rows) at rdi + 96 (c MOD 16) + 1536 (c DIV 16). *)

let p384_jscalarmul_transposeS_goal =
  let inputs = String.concat " /\\\n             "
   (map (fun r -> "read (memory :> bytes256 ("^jsm_addr "src" (32 * r)^")) s = row"^
                  string_of_int r) (0--15)) in
  let outputs = String.concat " /\\\n             "
   (flat(map (fun w -> map (fun h ->
     "read (memory :> bytes128 ("^jsm_addr "dst" (96 * w + 1536 * h)^")) s =\n\
             jsm_j16 (\\r. word_subword (EL r "^jsm_list "row"^":int256) ("^
             string_of_int(128 * h + 8 * w)^",8))") [0;1]) (0--15))) in
  let chunks = String.concat "; "
   (flat(map (fun w -> map (fun h ->
     "memory :> bytes128 ("^jsm_addr "dst" (96 * w + 1536 * h)^")") [0;1]) (0--15))) in
  parse_term(
  "!src dst "^String.concat " " (map (fun r -> "row"^string_of_int r) (0--15))^
  " pc stackpointer returnaddress.\n\
   ALL (nonoverlapping (word_sub stackpointer (word 520),528))\n\
       [(word pc,LENGTH p384_jscalarmul_routines_mc); (src,512); (dst,2992)] /\\\n\
   ALL (nonoverlapping (dst,2992))\n\
       [(word pc,LENGTH p384_jscalarmul_routines_mc); (src,512)]\n\
   ==> ensures x86\n\
        (\\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\\\n\
             read RIP s = word(pc + "^string_of_int jsm_rel_transposeS^") /\\\n\
             read RSP s = stackpointer /\\\n\
             read (memory :> bytes64 stackpointer) s = returnaddress /\\\n\
             read RSI s = src /\\ read RDI s = dst /\\\n             "^inputs^")\n\
        (\\s. read RIP s = returnaddress /\\\n\
             read RSP s = word_add stackpointer (word 8) /\\\n             "^outputs^")\n\
        (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX] ,,\n\
         MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM15] ,,\n\
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,\n\
         MAYCHANGE ["^chunks^"] ,,\n\
         MAYCHANGE [memory :> bytes(word_sub stackpointer (word 520),520)])");;

let P384_JSCALARMUL_TRANSPOSES = time prove
 (p384_jscalarmul_transposeS_goal,
  JSM_TRANSPOSE_TAC jsm_rel_transposeS 216
   ([`src:int64`; `dst:int64`] @
    map (fun r -> mk_var("row"^string_of_int r,`:int256`)) (0--15) @
    [`pc:num`]));;

(* ------------------------------------------------------------------------- *)
(* selrows: for 16 planes P_r (32 bytes at rsi + 32 r: entries 0..15 in the  *)
(* low lane, 16..31 in the high lane) and the controls ymm8, ymm9, row r at  *)
(* rdi + 32 r: byte j < 16 is the selection of plane r by the control bytes  *)
(* j and 16 + j of ymm8 (vpshufb of each lane, the lanes combined by xor),   *)
(* byte 16 + j the same by ymm9.                                             *)
(* ------------------------------------------------------------------------- *)

let jsm_psel = new_definition
 `jsm_psel (t:int128) (c:byte) =
    if bit 7 c then word 0
    else word_subword t (8 * val(word_subword c (0,4):4 word),8):byte`;;

let jsm_sel1 = new_definition
 `jsm_sel1 (P:int256) (c:int256) j =
    word_xor (jsm_psel (word_subword P (0,128)) (word_subword c (8 * j,8)))
             (jsm_psel (word_subword P (128,128)) (word_subword c (128 + 8 * j,8)))`;;

let jsm_srow = new_definition
 `jsm_srow (P:int256) (c8:int256) (c9:int256) =
    (word_join (jsm_j16 (\j. jsm_sel1 P c9 j)) (jsm_j16 (\j. jsm_sel1 P c8 j))
     :int256)`;;

let JSM_WORD256_BYTES = prove
 (`!x y:int256.
     x = y <=>
     !k. k < 32 ==> (word_subword x (8 * k,8):byte) = word_subword y (8 * k,8)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_256] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i DIV 8`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `bit (i MOD 8):byte->bool`) THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; DIMINDEX_8; DIMINDEX_256] THEN
  SUBGOAL_THEN `8 * i DIV 8 + i MOD 8 = i` SUBST1_TAC THENL
   [ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[ARITH_RULE `i MOD 8 < MIN 8 8 <=> i MOD 8 < 8`] THEN
  SIMP_TAC[MOD_LT_EQ; ARITH_EQ]);;

let JSM_WORD256_BYTES_LIST =
  CONV_RULE(RAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV))
   (SPEC_ALL JSM_WORD256_BYTES);;

let JSM_BYTE_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV WORD_SUBWORD_XOR ORELSEC REWR_CONV WORD_SUBWORD_AND ORELSEC
    REWR_CONV WORD_SUBWORD_OR ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let p384_jscalarmul_selrows_goal =
  let inputs = String.concat " /\\\n             "
   (map (fun r -> "read (memory :> bytes256 ("^jsm_addr "src" (32 * r)^")) s = pl"^
                  string_of_int r) (0--15)) in
  let outputs = String.concat " /\\\n             "
   (map (fun r -> "read (memory :> bytes256 ("^jsm_addr "dst" (32 * r)^")) s =\n\
             jsm_srow pl"^string_of_int r^" c8 c9") (0--15)) in
  parse_term(
  "!src dst c8 c9 "^String.concat " " (map (fun r -> "pl"^string_of_int r) (0--15))^
  " pc stackpointer returnaddress.\n\
   nonoverlapping (stackpointer,8) (word pc,LENGTH p384_jscalarmul_routines_mc) /\\\n\
   nonoverlapping (stackpointer,8) (src,512) /\\\n\
   nonoverlapping (stackpointer,8) (dst,512) /\\\n\
   ALL (nonoverlapping (dst,512))\n\
       [(word pc,LENGTH p384_jscalarmul_routines_mc); (src,512)]\n\
   ==> ensures x86\n\
        (\\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\\\n\
             read RIP s = word(pc + "^string_of_int jsm_rel_selrows^") /\\\n\
             read RSP s = stackpointer /\\\n\
             read (memory :> bytes64 stackpointer) s = returnaddress /\\\n\
             read RSI s = src /\\ read RDI s = dst /\\\n\
             read YMM8 s = c8 /\\ read YMM9 s = c9 /\\\n             "^inputs^")\n\
        (\\s. read RIP s = returnaddress /\\\n\
             read RSP s = word_add stackpointer (word 8) /\\\n             "^outputs^")\n\
        (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,\n\
         MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,\n\
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,\n\
         MAYCHANGE [memory :> bytes(dst,512)])");;

let P384_JSCALARMUL_SELROWS = time prove
 (p384_jscalarmul_selrows_goal,
  MAP_EVERY X_GEN_TAC
   ([`src:int64`; `dst:int64`; `c8:int256`; `c9:int256`] @
    map (fun r -> mk_var("pl"^string_of_int r,`:int256`)) (0--15) @
    [`pc:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P384_JSCALARMUL_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_SIMD_STEPS_TAC P384_JSCALARMUL_ROUTINES_EXEC (1--113) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[jsm_srow; jsm_j16; jsm_sel1; jsm_psel] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  GEN_REWRITE_TAC I [JSM_WORD256_BYTES_LIST] THEN
  REPEAT CONJ_TAC THEN CONV_TAC(BINOP_CONV JSM_BYTE_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The byte planes (planes: six transposeP calls) and the lookups (select:   *)
(* the controls, then six selrows + transposeS calls).                       *)
(* ------------------------------------------------------------------------- *)

(* The 16-byte chunk at byte offset a of the table TA. *)

let jsm_row = new_definition
 `jsm_row TA a = word((TA DIV 2 EXP (8 * a)) MOD 2 EXP 128):int128`;;

(* The controls of selrows for the digit bytes 16 h .. 16 h + 15 of D. *)

let jsm_cb = new_definition
 `jsm_cb (x:byte) g = word_add (word_xor (word_and x (word 31)) (word g)) (word 112):byte`;;

let jsm_ctrl = new_definition
 `jsm_ctrl D h =
    (word_join (jsm_j16 (\j. jsm_cb (word(limb 8 D (16 * h + j))) 16))
               (jsm_j16 (\j. jsm_cb (word(limb 8 D (16 * h + j))) 0)):int256)`;;

let jsm_rows_list h =
  "[" ^ String.concat "; "
   (map (fun r -> "jsm_row TA (16 * k + 96 * " ^ string_of_int r ^
                  (if h then " + 1536)" else ")")) (0--15)) ^ "]";;

let jsm_srows_list =
  "[" ^ String.concat "; "
   (map (fun r -> "jsm_srow (word(jsm_plane TA (16 * k + " ^ string_of_int r ^
                  "))) (jsm_ctrl D 0) (jsm_ctrl D 1)") (0--15)) ^ "]";;

(* ------------------------------------------------------------------------- *)
(* Bytes of words.                                                           *)
(* ------------------------------------------------------------------------- *)

let JSM_J16_BYTE = prove
 (`!f r. r < 16 ==> word_subword (jsm_j16 f) (8 * r,8):byte = f r`,
  GEN_TAC THEN REWRITE_TAC[jsm_j16] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let JSM_J16_EQ = prove
 (`!f g. (!r. r < 16 ==> f r = g r) ==> jsm_j16 f = jsm_j16 g`,
  REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[jsm_j16]);;

let JSM_JOIN256_BYTE = prove
 (`!(x:int128) (y:int128) e.
     e < 32
     ==> word_subword (word_join x y:int256) (8 * e,8):byte =
         if e < 16 then word_subword y (8 * e,8)
         else word_subword x (8 * (e - 16),8)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`e:num`,`e:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let JSM_WORD_LIMB8 = prove
 (`!(w:N word) k. word_subword w (8 * k,8):byte = word(limb 8 (val w) k)`,
  REWRITE_TAC[word_subword; limb]);;

let JSM_VAL_WORD_AND_31 = prove
 (`!n. n < 256 ==> val(word_and (word n:byte) (word 31)) = n MOD 32`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word n:byte`; `5`] VAL_WORD_AND_MASK_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT]);;


let JSM_ROW_BYTE = prove
 (`!TA a w. w < 16
            ==> word_subword (jsm_row TA a) (8 * w,8):byte = word(limb 8 TA (a + w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jsm_row; JSM_WORD_LIMB8] THEN
  AP_TERM_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_128; MOD_MOD_REFL] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`] THEN
  ASM_SIMP_TAC[JSM_LIMB8_SLICE]);;

let JSM_SUBWORD_PLANE = prove
 (`!TA b e. e < 32
            ==> word_subword (word(jsm_plane TA b):int256) (8 * e,8):byte =
                word(limb 8 TA (96 * e + b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[JSM_WORD_LIMB8] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_256] THEN
  SIMP_TAC[MOD_LT; JSM_PLANE_BOUND] THEN ASM_SIMP_TAC[JSM_PLANE_LIMB]);;

(* ------------------------------------------------------------------------- *)
(* The selection of selrows with the controls of D.                          *)
(* ------------------------------------------------------------------------- *)

let JSM_SEL2 = prove
 (`!(P:int256) x.
     word_xor (jsm_psel (word_subword P (0,128)) (jsm_cb x 0))
              (jsm_psel (word_subword P (128,128)) (jsm_cb x 16)) =
     word_subword P (8 * val(word_and x (word 31):byte),8)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `?t. t < 32 /\ word_and x (word 31):byte = word t`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `val(word_and x (word 31):byte)` THEN REWRITE_TAC[WORD_VAL] THEN
    MP_TAC(ISPECL [`x:byte`; `5`] VAL_WORD_AND_MASK_WORD) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[jsm_cb; jsm_psel; VAL_WORD; DIMINDEX_8] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `t < 32 ==> t < 2 EXP 8`] THEN
  UNDISCH_TAC `t < 32` THEN SPEC_TAC(`t:num`,`t:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_XOR_0] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let JSM_CTRL_BYTE = prove
 (`!D h j.
     j < 16
     ==> word_subword (jsm_ctrl D h) (8 * j,8):byte =
         jsm_cb (word(limb 8 D (16 * h + j))) 0 /\
         word_subword (jsm_ctrl D h) (128 + 8 * j,8):byte =
         jsm_cb (word(limb 8 D (16 * h + j))) 16`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jsm_ctrl] THENL
   [MP_TAC(ISPECL
     [`jsm_j16 (\j. jsm_cb (word(limb 8 D (16 * h + j))) 16)`;
      `jsm_j16 (\j. jsm_cb (word(limb 8 D (16 * h + j))) 0)`; `j:num`]
     JSM_JOIN256_BYTE);
    MP_TAC(ISPECL
     [`jsm_j16 (\j. jsm_cb (word(limb 8 D (16 * h + j))) 16)`;
      `jsm_j16 (\j. jsm_cb (word(limb 8 D (16 * h + j))) 0)`; `j + 16`]
     JSM_JOIN256_BYTE)] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < 16 ==> j < 32 /\ j + 16 < 32 /\ ~(j + 16 < 16)`;
               ARITH_RULE `8 * (j + 16) = 128 + 8 * j`; ADD_SUB] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[JSM_J16_BYTE]);;

let JSM_SROW_BYTE = prove
 (`!(P:int256) D c.
     c < 32
     ==> word_subword (jsm_srow P (jsm_ctrl D 0) (jsm_ctrl D 1)) (8 * c,8):byte =
         word_subword P (8 * jsm_idx D c,8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jsm_srow] THEN
  ASM_SIMP_TAC[JSM_JOIN256_BYTE] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[JSM_J16_BYTE; ARITH_RULE `~(c < 16) /\ c < 32 ==> c - 16 < 16`] THEN
  REWRITE_TAC[jsm_sel1] THEN
  ASM_SIMP_TAC[JSM_CTRL_BYTE; ARITH_RULE `~(c < 16) /\ c < 32 ==> c - 16 < 16`] THEN
  REWRITE_TAC[JSM_SEL2; jsm_idx] THEN
  REWRITE_TAC[ARITH_RULE `16 * 0 + c = c`] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(c < 16) ==> 16 * 1 + c - 16 = c`] THEN
  SIMP_TAC[JSM_VAL_WORD_AND_31; JSM_LIMB8_LT]);;

(* ------------------------------------------------------------------------- *)
(* The rows of the transpositions.                                           *)
(* ------------------------------------------------------------------------- *)

let JSM_EL_ROWS = prove
 (parse_term("!TA k e. e < 16 ==> EL e " ^ jsm_rows_list false ^
             " = jsm_row TA (16 * k + 96 * e) /\\ EL e " ^ jsm_rows_list true ^
             " = jsm_row TA (16 * k + 96 * e + 1536)"),
  GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let JSM_EL_SROWS = prove
 (parse_term("!TA D k e. e < 16 ==> EL e " ^ jsm_srows_list ^
             " = jsm_srow (word(jsm_plane TA (16 * k + e))) (jsm_ctrl D 0) (jsm_ctrl D 1)"),
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

(* Column w of transposeP for block k of the table: plane 16 k + w. *)

let JSM_TRANSPOSEP_PLANE = prove
 (parse_term("!TA k w p. w < 16 /\\ p = 8 * w ==>\n\
   (word_join (jsm_j16 (\\r. word_subword (EL r " ^ jsm_rows_list true ^ ":int128) (p,8)))\n\
              (jsm_j16 (\\r. word_subword (EL r " ^ jsm_rows_list false ^ ":int128) (p,8))):int256) =\n\
   word(jsm_plane TA (16 * k + w))"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  GEN_REWRITE_TAC I [JSM_WORD256_BYTES] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[JSM_JOIN256_BYTE; JSM_SUBWORD_PLANE] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[JSM_J16_BYTE; ARITH_RULE `~(e < 16) /\ e < 32 ==> e - 16 < 16`] THEN
  ASM_SIMP_TAC[JSM_EL_ROWS; ARITH_RULE `~(e < 16) /\ e < 32 ==> e - 16 < 16`] THEN
  ASM_SIMP_TAC[JSM_ROW_BYTE] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

(* Column c of transposeS for block k of the selected rows. *)

let JSM_TRANSPOSES_CHUNK = prove
 (parse_term("!TA D k c p. c < 32 /\\ p = 8 * c ==>\n\
   jsm_j16 (\\r. word_subword (EL r " ^ jsm_srows_list ^ ":int256) (p,8)) =\n\
   jsm_j16 (\\r. word(limb 8 TA (96 * jsm_idx D c + 16 * k + r)))"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  MATCH_MP_TAC JSM_J16_EQ THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[JSM_EL_SROWS; JSM_SROW_BYTE; JSM_SUBWORD_PLANE; JSM_IDX_LT]);;

(* ------------------------------------------------------------------------- *)
(* Regions from their chunks.                                                *)
(* ------------------------------------------------------------------------- *)

let JSM_READ_BYTES256_BYTES8 = prove
 (`!(a:int64) s w r.
     read (memory :> bytes256 a) s = w /\ r < 32
     ==> read (memory :> bytes8 (word_add a (word r))) s =
         word_subword w (8 * r,8)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[word_subword] THEN
  REWRITE_TAC[bytes256; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_256] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 256 = 2 EXP (8 * 32)`; READ_BYTES_MOD_LEN] THEN
  REWRITE_TAC[GSYM limb] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_SIMP_TAC[JSM_READ_BYTES_LIMB; WORD_VAL]);;


let JSM_READ_PLANES = prove
 (`!(a:int64) s TA.
     (!b. b < 96
          ==> read (memory :> bytes256 (word_add a (word (32 * b)))) s =
              word(jsm_plane TA b))
     ==> read (memory :> bytes(a,3072)) s = jsm_planes TA`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JSM_READ_BYTES_BYTEWISE THEN
  CONJ_TAC THENL
   [REWRITE_TAC[jsm_planes] THEN
    SUBST1_TAC(ARITH_RULE `8 * 3072 = 256 * 96`) THEN
    MATCH_MP_TAC JSM_DIGITSUM_BOUND THEN REWRITE_TAC[JSM_PLANE_BOUND];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i DIV 32`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`word_add a (word (32 * i DIV 32)):int64`; `s:x86state`;
                 `word(jsm_plane TA (i DIV 32)):int256`; `i MOD 32`]
    JSM_READ_BYTES256_BYTES8) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `32 * i DIV 32 + i MOD 32 = i`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[JSM_WORD_LIMB8; VAL_WORD; DIMINDEX_256] THEN
  SIMP_TAC[MOD_LT; JSM_PLANE_BOUND] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM JSM_PLANES_LIMB; ARITH_RULE `i < 3072 ==> i DIV 32 < 96`] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`] THEN
  SIMP_TAC[JSM_LIMB8_LIMB; MOD_LT_EQ; ARITH_EQ] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

let JSM_READ_SELECTED = prove
 (`!(a:int64) s TA D.
     (!c k. c < 32 /\ k < 6
            ==> read (memory :> bytes128 (word_add a (word (96 * c + 16 * k)))) s =
                jsm_j16 (\r. word(limb 8 TA (96 * jsm_idx D c + 16 * k + r))))
     ==> read (memory :> bytes(a,3072)) s = jsm_selected TA D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JSM_READ_BYTES_BYTEWISE THEN
  REWRITE_TAC[JSM_SELECTED_BOUND] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[JSM_SELECTED_LIMB] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i DIV 96`; `(i MOD 96) DIV 16`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`word_add a (word (96 * i DIV 96 + 16 * (i MOD 96) DIV 16)):int64`;
    `s:x86state`;
    `jsm_j16 (\r. word(limb 8 TA (96 * jsm_idx D (i DIV 96) +
                                  16 * (i MOD 96) DIV 16 + r)))`;
    `i MOD 16`] JSM_READ_BYTES128_BYTES8) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `i MOD 16 = (i MOD 96) MOD 16` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `96 = 16 * 6`; MOD_MOD]; ALL_TAC] THEN
  SUBGOAL_THEN `(96 * i DIV 96 + 16 * (i MOD 96) DIV 16) + (i MOD 96) MOD 16 = i`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[JSM_J16_BYTE; MOD_LT_EQ; ARITH_EQ] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* planes and select.                                                        *)
(* ------------------------------------------------------------------------- *)

let JSM_NORM_ADDR_CONV = TOP_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV;;

(* A call of a routine of the blob: the call is stepped, then the routine's
   theorem is instantiated with the terms of ilist (in the state s at the
   routine's entry; reads are replaced by their values from the assumptions,
   addresses normalized) and its addresses are normalized. *)

let JSM_NCALL_TAC th ilist (asl,w) =
  let exec = P384_JSCALARMUL_ROUTINES_EXEC
  and mc = p384_jscalarmul_routines_mc in
  let n = jsm_state_num (asl,w) in
  (X86_STEPS_TAC exec [n+1] THEN
   (fun (asl,w) ->
     let sv = mk_var("s"^string_of_int(n+1),`:x86state`) in
     let is_rd t =
       is_eq t &&
       (try fst(dest_const(fst(strip_comb(lhs t)))) = "read"
        with Failure _ -> false) in
     let eqs = filter (is_rd o concl) (map snd asl) in
     let ev t =
       let t1 = vsubst [sv,`s:x86state`] t in
       rhs(concl((REWRITE_CONV eqs THENC JSM_NORM_ADDR_CONV THENC
                  REWRITE_CONV eqs) t1)) in
     let th' = CONV_RULE JSM_NORM_ADDR_CONV (SPECL (map ev ilist) th) in
     X86_SUBROUTINE_SIM_TAC (mc,exec,0,mc,th') [] (n+2) (asl,w))) (asl,w);;

(* Discard the assumptions satisfying p. *)

let JSM_DISCARD_TAC p =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (p o concl)));;

let jsm_mentions c t =
  can (find_term (fun u -> is_const u && fst(dest_const u) = c)) t;;

(* ------------------------------------------------------------------------- *)
(* planes: rdi = the planes (3072 bytes), rsi = the table TA.                *)
(* ------------------------------------------------------------------------- *)

let JSM_ROW_READ = prove
 (`!(a:int64) k s TA N.
     read (memory :> bytes(a,N)) s = TA /\ k + 16 <= N
     ==> read (memory :> bytes128 (word_add a (word k))) s = jsm_row TA k`,
  REWRITE_TAC[jsm_row] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC JSM_READ_BYTES128_SUB THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[]);;

(* The rows of block k at the current state, from the table's fact. *)

let JSM_ROWS_TAC k (asl,w) =
  let n = jsm_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = subst [sv,`s:x86state`]
    `read (memory :> bytes(tab,3072)) s = TA` in
  let th0 = snd(find (fun (_,th) -> concl th = pat) asl) in
  let fact (r,h) =
    let kt = parse_term("16 * " ^ string_of_int k ^ " + 96 * " ^ string_of_int r ^
                        (if h then " + 1536" else "")) in
    let side = ARITH_RULE(mk_binop `(<=):num->num->bool`
                 (mk_binop `(+):num->num->num` kt `16`) `3072`) in
    let th = MP (SPECL [`tab:int64`; kt; sv; `TA:num`; `3072`] JSM_ROW_READ)
                (CONJ th0 side) in
    CONV_RULE(LAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0])) th in
  MAP_EVERY (fun rh -> ASSUME_TAC(fact rh))
    (allpairs (fun h r -> (r,h)) [false;true] (0--15)) (asl,w);;

let jsm_transposeP_ilist k =
  let row r h =
    parse_term("jsm_row TA (16 * " ^ string_of_int k ^ " + 96 * " ^ string_of_int r ^
               (if h then " + 1536)" else ")")) in
  [`read RSI s`; `read RDI s`] @ map (fun r -> row r false) (0--15) @
  map (fun r -> row r true) (0--15) @
  [`pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

(* An output fact of transposeP as the plane. *)

let JSM_PLANE_FACT_RULE th =
  let t = rhs(concl th) in
  let hi = lhand t in
  let bod = body(rand hi) in
  let p = fst(dest_pair(rand bod)) in
  let e0 = hd(dest_list(rand(lhand bod))) in
  let ta = rand(rator e0) and arg = rand e0 in
  let k = rand(lhand arg) in
  let w = mk_small_numeral(dest_small_numeral p / 8) in
  let lem = SPECL [ta; k; w; p] JSM_TRANSPOSEP_PLANE in
  let ante = EQT_ELIM(NUM_REDUCE_CONV(lhand(concl lem))) in
  CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_REDUCE_CONV)))
    (TRANS th (MP lem ante));;

let jsm_planes_depth = 536;;

let p384_jscalarmul_planes_goal = jsm_chain_subst jsm_planes_depth jsm_rel_planes
 `!pl tab TA pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pl,3072); (tab,3072)] /\
     ALL (nonoverlapping (pl,3072))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (tab,3072)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [pl; tab] s /\
               read (memory :> bytes(tab,3072)) s = TA)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(pl,3072)) s = jsm_planes TA)
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RSI; RDI] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pl,3072);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let JSM_PLANES_BLOCK_TAC k =
  JSM_ROWS_TAC k THEN
  JSM_NCALL_TAC P384_JSCALARMUL_TRANSPOSEP (jsm_transposeP_ilist k) THEN
  JSM_DISCARD_TAC (fun t -> is_eq t && jsm_mentions "jsm_row" (rhs t) &&
                            not(jsm_mentions "word_join" (rhs t))) THEN
  RULE_ASSUM_TAC(fun th -> try JSM_PLANE_FACT_RULE th with Failure _ -> th);;

let P384_JSCALARMUL_PLANES = time prove
 (p384_jscalarmul_planes_goal,
  let exec = P384_JSCALARMUL_ROUTINES_EXEC in
  MAP_EVERY X_GEN_TAC [`pl:int64`; `tab:int64`; `TA:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC jsm_planes_depth THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC exec [1] THEN
  JSM_PLANES_BLOCK_TAC 0 THEN
  JSM_STEPS_TAC exec 2 THEN JSM_PLANES_BLOCK_TAC 1 THEN
  JSM_STEPS_TAC exec 2 THEN JSM_PLANES_BLOCK_TAC 2 THEN
  JSM_STEPS_TAC exec 2 THEN JSM_PLANES_BLOCK_TAC 3 THEN
  JSM_STEPS_TAC exec 2 THEN JSM_PLANES_BLOCK_TAC 4 THEN
  JSM_STEPS_TAC exec 2 THEN JSM_PLANES_BLOCK_TAC 5 THEN
  JSM_STEPS_TAC exec 3 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC JSM_READ_PLANES THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* select: rdi = the 32 entries, rsi = the planes of TA, rdx = the 32 digit  *)
(* bytes D.                                                                  *)
(* ------------------------------------------------------------------------- *)

let JSM_PLANE_READ = prove
 (`!(a:int64) b s TA.
     read (memory :> bytes(a,3072)) s = jsm_planes TA /\ b < 96
     ==> read (memory :> bytes256 (word_add a (word (32 * b)))) s =
         word(jsm_plane TA b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `32 * b`; `3072`; `jsm_planes TA`; `s:x86state`]
    JSM_READ_BYTES256_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM limb; ARITH_RULE `8 * 32 * b = 256 * b`] THEN
  ASM_SIMP_TAC[JSM_PLANES_LIMB]);;

(* The planes of block k at the current state. *)

let JSM_PLANEREADS_TAC k (asl,w) =
  let n = jsm_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = subst [sv,`s:x86state`]
    `read (memory :> bytes(pl,3072)) s = jsm_planes TA` in
  let th0 = snd(find (fun (_,th) -> concl th = pat) asl) in
  let fact r =
    let bt = parse_term("16 * " ^ string_of_int k ^ " + " ^ string_of_int r) in
    let side = ARITH_RULE(mk_binop `(<):num->num->bool` bt `96`) in
    let th = MP (SPECL [`pl:int64`; bt; sv; `TA:num`] JSM_PLANE_READ)
                (CONJ th0 side) in
    CONV_RULE(LAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0])) th in
  MAP_EVERY (fun r -> ASSUME_TAC(fact r)) (0--15) (asl,w);;

let jsm_selrows_ilist k =
  [`read RSI s`; `read RDI s`; `read YMM8 s`; `read YMM9 s`] @
  map (fun r -> parse_term("word(jsm_plane TA (16 * " ^ string_of_int k ^ " + " ^
                           string_of_int r ^ ")):int256")) (0--15) @
  [`pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let jsm_transposeS_ilist =
  [`read RSI s`; `read RDI s`] @
  map (fun r ->
    if r = 0 then `read (memory :> bytes256 (read RSI s)) s`
    else subst [mk_small_numeral(32 * r),`k:num`]
          `read (memory :> bytes256 (word_add (read RSI s) (word k))) s`) (0--15) @
  [`pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

(* An output fact of transposeS as the chunk of the selected entry. *)

let JSM_CHUNK_FACT_RULE th =
  let t = rhs(concl th) in
  let bod = body(rand t) in
  let p = fst(dest_pair(rand bod)) in
  let e0 = hd(dest_list(rand(lhand bod))) in
  let pw,c8,_ = (fun (f,args) -> match args with [a;b;c] -> a,b,c
                                  | _ -> failwith "JSM_CHUNK_FACT_RULE")
                (strip_comb e0) in
  let pt = rand pw in
  let ta = rand(rator pt) and k = rand(lhand(rand pt)) in
  let d = rand(rator c8) in
  let c = mk_small_numeral(dest_small_numeral p / 8) in
  let lem = SPECL [ta; d; k; c; p] JSM_TRANSPOSES_CHUNK in
  let ante = EQT_ELIM(NUM_REDUCE_CONV(lhand(concl lem))) in
  CONV_RULE(RAND_CONV NUM_REDUCE_CONV THENC
            LAND_CONV(REWRITE_CONV[WORD_ADD_0]))
    (TRANS th (MP lem ante));;

let JSM_ROW_BYTE_NUM_CONV tm =
  match tm with
    Comb(Comb(Const("word_subword",_),Comb(Comb(Const("jsm_row",_),x),a)),pr) ->
      let p,l = dest_pair pr in
      let n = dest_small_numeral p in
      if dest_small_numeral l <> 8 || n mod 8 <> 0 || n >= 128
      then failwith "JSM_ROW_BYTE_NUM_CONV" else
      let th = SPECL [x; a; mk_small_numeral(n / 8)] JSM_ROW_BYTE in
      let th' = MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))) in
      let th'' = CONV_RULE(LAND_CONV(RAND_CONV(LAND_CONV NUM_MULT_CONV))) th' in
      CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_REDUCE_CONV))) th''
  | _ -> failwith "JSM_ROW_BYTE_NUM_CONV";;

(* The controls computed by the prologue (YMM8, YMM9) as jsm_ctrl D 0, 1. *)

let JSM_CTRL_TAC reg h (asl,w) =
  let n = jsm_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = mk_comb(mk_comb(`read:(x86state,int256)component->x86state->int256`,reg),sv) in
  let goal = mk_eq(rd,mk_comb(mk_comb(`jsm_ctrl`,`D:num`),mk_small_numeral h)) in
  (SUBGOAL_THEN goal MP_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     GEN_REWRITE_TAC I [JSM_WORD256_BYTES_LIST] THEN
     REWRITE_TAC[jsm_ctrl; jsm_j16; jsm_cb] THEN
     CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
     REPEAT CONJ_TAC THEN CONV_TAC(BINOP_CONV JSM_BYTE_CONV) THEN
     CONV_TAC(ONCE_DEPTH_CONV JSM_ROW_BYTE_NUM_CONV) THEN
     REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
     JSM_DISCARD_TAC (fun t -> is_eq t && lhs t = rd) THEN DISCH_TAC]) (asl,w);;

let JSM_SELECT_BLOCK_TAC k =
  let exec = P384_JSCALARMUL_ROUTINES_EXEC in
  JSM_STEPS_TAC exec 2 THEN
  JSM_PLANEREADS_TAC k THEN
  JSM_NCALL_TAC P384_JSCALARMUL_SELROWS (jsm_selrows_ilist k) THEN
  JSM_DISCARD_TAC (fun t -> is_eq t && is_comb(rhs t) &&
                            jsm_mentions "jsm_plane" (rhs t) &&
                            not(jsm_mentions "jsm_srow" (rhs t))) THEN
  JSM_STEPS_TAC exec 2 THEN
  JSM_NCALL_TAC P384_JSCALARMUL_TRANSPOSES jsm_transposeS_ilist THEN
  RULE_ASSUM_TAC(fun th ->
    if jsm_mentions "jsm_j16" (concl th) && jsm_mentions "jsm_srow" (concl th)
    then JSM_CHUNK_FACT_RULE th else th);;

let JSM_D_ROWS_TAC =
  W(fun (asl,w) ->
    let th0 = snd(find (fun (_,th) ->
      concl th = `read (memory :> bytes(pd,32)) s0 = D`) asl) in
    let fact k =
      let th = MP (SPECL [`pd:int64`; mk_small_numeral k; `s0:x86state`; `D:num`;
                          `32`] JSM_ROW_READ)
                  (CONJ th0 (ARITH_RULE(subst [mk_small_numeral k,`k:num`]
                                         `k + 16 <= 32`))) in
      REWRITE_RULE[WORD_ADD_0] th in
    ASSUME_TAC(fact 0) THEN ASSUME_TAC(fact 16));;

let jsm_select_depth = 1064;;

let p384_jscalarmul_select_goal = jsm_chain_subst jsm_select_depth jsm_rel_select
 `!out pl pd TA D pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (out,3072); (pl,3072);
          (pd,32)] /\
     ALL (nonoverlapping (out,3072))
         [(word pc,LENGTH p384_jscalarmul_routines_mc); (pl,3072); (pd,32)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; pl; pd] s /\
               read (memory :> bytes(pl,3072)) s = jsm_planes TA /\
               read (memory :> bytes(pd,32)) s = D)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(out,3072)) s = jsm_selected TA D)
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RSI; RDI] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,3072);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let P384_JSCALARMUL_SELECT = time prove
 (p384_jscalarmul_select_goal,
  let exec = P384_JSCALARMUL_ROUTINES_EXEC in
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `pl:int64`; `pd:int64`; `TA:num`; `D:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC jsm_select_depth THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`] THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_D_ROWS_TAC THEN
  X86_STEPS_TAC exec (1--26) THEN
  JSM_CTRL_TAC `YMM8` 0 THEN JSM_CTRL_TAC `YMM9` 1 THEN
  JSM_SELECT_BLOCK_TAC 0 THEN JSM_SELECT_BLOCK_TAC 1 THEN
  JSM_SELECT_BLOCK_TAC 2 THEN JSM_SELECT_BLOCK_TAC 3 THEN
  JSM_SELECT_BLOCK_TAC 4 THEN JSM_SELECT_BLOCK_TAC 5 THEN
  JSM_STEPS_TAC exec 5 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC JSM_READ_SELECTED THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main code, from pc + 0x11 (after the pushes and the frame allocation) *)
(* to pc + 0x2c7. It runs with RSP = stackpointer + 1072; the routines use   *)
(* the 1072 bytes below (select's 1064 plus its return address). Frame       *)
(* (from the main RSP): res at 0, point at 8, NEGM at 16, u at 24, the 64    *)
(* digit bytes at 72, F at 136, the state at 192, the table (then the        *)
(* entries) at 448, the table temporaries (then the planes) at 3520.         *)
(* ------------------------------------------------------------------------- *)

let jsm_main_frame =
 [`read RSP s = word_add stackpointer (word 1072)`;
  `read (memory :> bytes64 (word_add stackpointer (word 1072))) s = res`;
  `read (memory :> bytes64 (word_add stackpointer (word 1080))) s = point`;
  `read (memory :> bytes (point,8 * 6)) s = x`;
  `read (memory :> bytes (word_add point (word 48),8 * 6)) s = y`;
  `read (memory :> bytes (word_add point (word 96),8 * 6)) s = z`];;

(* After the reduction k = n MOD n_384 (pc + 0x8e). *)

let jsm_main_a = mk_abs(`s:x86state`, list_mk_conj
  (jsm_main_frame @
   [`bignum_of_wordlist [read R8 s; read R9 s; read R10 s; read R11 s;
                         read R12 s; read R13 s] = n MOD n_384`]));;

(* After the recoding: NEGM and u stored (pc + 0x1d4). *)

let jsm_main_b = mk_abs(`s:x86state`, list_mk_conj
  (jsm_main_frame @
   [`read (memory :> bytes64 (word_add stackpointer (word 1088))) s =
     (if jsm_flip n then word 18446744073709551615 else word 0)`;
    `read (memory :> bytes (word_add stackpointer (word 1096),8 * 6)) s =
     jsm_u n`]));;

let JSM_MAIN_A_TAC =
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 6)) s0` THEN
  X86_ACCSTEPS_TAC P384_JSCALARMUL_EXEC [16;18;20;21;22;23] (1--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `carry_s23 <=> n < n_384` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o snd) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `n < 2 EXP (64 * 6)` THEN REWRITE_TAC[n_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COND_SWAP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The main correctness goal (the core: between the frame set-up and the     *)
(* frame release).                                                           *)
(* ------------------------------------------------------------------------- *)

let JSM_MAIN_INIT_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `n:num`; `x:num`; `y:num`;
    `z:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES];;

(* ------------------------------------------------------------------------- *)
(* The recoding (pc + 0x8e .. 0x1d4), in two parts: the odd one of k and     *)
(* n_384 - k with NEGM = -1 iff k is even (pc + 0x125); then the n_384 + z   *)
(* case for a small other one z, the flip of NEGM, u = K DIV 2 + 2^383.      *)
(* ------------------------------------------------------------------------- *)

let jsm_main_b1 = mk_abs(`s:x86state`, list_mk_conj
  (jsm_main_frame @
   [`read (memory :> bytes64 (word_add stackpointer (word 1088))) s =
     (if ODD(n MOD n_384) then word 0 else word 18446744073709551615)`;
    `bignum_of_wordlist [read R8 s; read R9 s; read R10 s; read R11 s;
                         read R12 s; read R13 s] = jsm_kodd n`;
    `bignum_of_wordlist [read RBX s; read RCX s; read RDX s; read RBP s;
                         read RDI s; read RAX s] = jsm_kev n`]));;

let JSM_ABBREV_REGS_TAC p rs =
  MAP_EVERY (fun (k,r) ->
    ABBREV_TAC(mk_eq(mk_var(p^string_of_int k,`:int64`),
      list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                   [r;`s0:x86state`]))))
   (zip (0--(length rs - 1)) rs);;

let JSM_SHIFT1_BTS = prove
 (`!s0 s1 s2 s3 s4 s5:int64.
     bignum_of_wordlist
      [word_subword (word_join s1 s0:int128) (1,64);
       word_subword (word_join s2 s1:int128) (1,64);
       word_subword (word_join s3 s2:int128) (1,64);
       word_subword (word_join s4 s3:int128) (1,64);
       word_subword (word_join s5 s4:int128) (1,64);
       word_or (word_ushr s5 1) (word 9223372036854775808)] =
     bignum_of_wordlist [s0; s1; s2; s3; s4; s5] DIV 2 + 2 EXP 383`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join s1 s0:int128) (1,64);
      word_subword (word_join s2 s1:int128) (1,64);
      word_subword (word_join s3 s2:int128) (1,64);
      word_subword (word_join s4 s3:int128) (1,64);
      word_subword (word_join s5 s4:int128) (1,64);
      word_ushr s5 1] =
    bignum_of_wordlist [s0; s1; s2; s3; s4; s5] DIV 2`
  (SUBST1_TAC o SYM) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(s0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    REWRITE_TAC[bignum_of_wordlist] THEN
    SUBGOAL_THEN
     `val(word_or (word_ushr (s5:int64) 1) (word 9223372036854775808)) =
      val(word_ushr s5 1) + 2 EXP 63`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o
        lhand o snd) THEN
      ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
      ARITH_TAC]]);;

let JSM_EVEN_WORD = prove
 (`!(f0:int64) l.
     EVEN(bignum_of_wordlist (CONS f0 l)) <=> ~bit 0 f0`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
  REWRITE_TAC[BIT_LSB; NOT_ODD]);;

let JSM_MAIN_B1_TAC =
  ENSURES_INIT_TAC "s0" THEN
  JSM_ABBREV_REGS_TAC "k_" [`R8`; `R9`; `R10`; `R11`; `R12`; `R13`] THEN
  X86_ACCSTEPS_TAC P384_JSCALARMUL_EXEC [7;8;9;10;11;12] (1--34) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[jsm_kodd; jsm_kev] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n MOD n_384`)) THEN
  REWRITE_TAC[GSYM NOT_EVEN; JSM_EVEN_WORD] THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  SUBGOAL_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5] < n_384`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MOD_LT_EQ; n_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s12` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `carry_s12 <=> n_384 < bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5]`
     SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
      REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s7; sum_s8; sum_s9; sum_s10; sum_s11; sum_s12] =
    n_384 - bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
     `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5] < n_384`] THEN
    REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    REWRITE_TAC[BITVAL_CLAUSES; ASSUME `~carry_s12`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  BOOL_CASES_TAC `bit 0 (k_0:int64)` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

let JSM_SMALL_TEST = prove
 (`!q0 q1 q2 q3 q4 q5:int64.
     val(word_or (word_or (word_or (word_or (word_or (word_ushr q0 8) q1) q2)
                          q3) q4) q5) < 1 <=>
     bignum_of_wordlist [q0; q1; q2; q3; q4; q5] < 256`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `x < 1 <=> x = 0`; VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_USHR] THEN
  SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let JSM_SMALL_WORDS = prove
 (`!q0 q1 q2 q3 q4 q5:int64.
     bignum_of_wordlist [q0; q1; q2; q3; q4; q5] < 256
     ==> val q0 < 256 /\ q1 = word 0 /\ q2 = word 0 /\ q3 = word 0 /\
         q4 = word 0 /\ q5 = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; bignum_of_wordlist] THEN
  ARITH_TAC);;

let JSM_MAIN_B2_TAC =
  ENSURES_INIT_TAC "s0" THEN
  JSM_ABBREV_REGS_TAC "q_" [`RBX`; `RCX`; `RDX`; `RBP`; `RDI`; `RAX`] THEN
  JSM_ABBREV_REGS_TAC "o_" [`R8`; `R9`; `R10`; `R11`; `R12`; `R13`] THEN
  X86_STEPS_TAC P384_JSCALARMUL_EXEC (1--36) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[JSM_SMALL_TEST] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[jsm_flip] THEN
    ASM_CASES_TAC `ODD(n MOD n_384)` THEN ASM_CASES_TAC `jsm_kev n < 256` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[JSM_SMALL_TEST] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[JSM_SHIFT1_BTS; jsm_u] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[jsm_kk] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `jsm_kev n`
    then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP JSM_SMALL_WORDS) THEN
  ASM_REWRITE_TAC[bignum_of_wordlist; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `17072048233947408755 + val(q_0:int64) < 18446744073709551616`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]] THEN
  REWRITE_TAC[n_384] THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The calls (pc + 0x1d4 .. 0x2c7).                                          *)
(* ------------------------------------------------------------------------- *)

(* A call of a routine of the blob at offset off of mc: as JSM_NCALL_TAC. *)

let JSM_GCALL_TAC (mc,exec,off,submc) th ilist (asl,w) =
  let n = jsm_state_num (asl,w) in
  (X86_STEPS_TAC exec [n+1] THEN
   (fun (asl,w) ->
     let sv = mk_var("s"^string_of_int(n+1),`:x86state`) in
     let is_rd t =
       is_eq t &&
       (try fst(dest_const(fst(strip_comb(lhs t)))) = "read"
        with Failure _ -> false) in
     let eqs = filter (is_rd o concl) (map snd asl) in
     let ev t =
       let t1 = vsubst [sv,`s:x86state`] t in
       rhs(concl((REWRITE_CONV eqs THENC JSM_NORM_ADDR_CONV THENC
                  REWRITE_CONV eqs) t1)) in
     let th' = CONV_RULE JSM_NORM_ADDR_CONV (SPECL (map ev ilist) th) in
     X86_SUBROUTINE_SIM_TAC (mc,exec,off,submc,th') [] (n+2) (asl,w))) (asl,w);;

let JSM_MAIN_CALL_TAC =
  JSM_GCALL_TAC (p384_jscalarmul_tmc,P384_JSCALARMUL_EXEC,jsm_blob0 - 4,
                 p384_jscalarmul_routines_mc);;

let jsm_main_tail =
  [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral(jsm_blob0 - 4));
   `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let jsm_rd r =
  mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,r),
          `s:x86state`);;

(* read (memory :> bytes(a + k,n)) s, with a + k normalized and 8 * 6 for 48. *)

let jsm_mrd a k n =
  let addr = if k = 0 then a else
    (try let b,c = dest_binop `word_add:int64->int64->int64` a in
         let m = dest_small_numeral(rand c) in
         mk_binop `word_add:int64->int64->int64` b
           (mk_comb(`word:num->int64`,mk_small_numeral(m + k)))
     with Failure _ ->
       mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
               mk_comb(`word:num->int64`,mk_small_numeral k))) in
  let len = if n = 48 then `8 * 6` else mk_small_numeral n in
  subst [addr,`a:int64`; len,`n:num`]
    `read (memory :> bytes (a,n)) s`;;

(* From |- read (memory :> bytes(a,N)) s = Z the read of m bytes at a + k. *)

let JSM_SUBREAD_RULE th k m =
  let l = lhs(concl th) in
  let comp = rand(rator l) in
  let a,nn = dest_pair(rand(rand comp)) in
  let s = rand l in
  let z = rhs(concl th) in
  let lem = SPECL [a; mk_small_numeral k; mk_small_numeral m; nn; z; s]
              JSM_READ_BYTES_SUB in
  let side = EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool`
               (mk_binop `(+):num->num->num` (mk_small_numeral k)
                         (mk_small_numeral m)) nn)) in
  CONV_RULE(LAND_CONV(JSM_NORM_ADDR_CONV THENC REWRITE_CONV[WORD_ADD_0]))
    (MP lem (CONJ th side));;

let JSM_FACT_TAC tm ttac (asl,w) =
  let th = snd(find (fun (_,th) -> concl th = tm) asl) in
  ttac th (asl,w);;

let JSM_ENT_READ = prove
 (`!(a:int64) s TA e.
     read (memory :> bytes(a,3072)) s = TA /\ e < 32
     ==> read (memory :> bytes(word_add a (word (96 * e)),8 * 6)) s =
         jsm_ent_x TA e /\
         read (memory :> bytes(word_add a (word (96 * e + 48)),8 * 6)) s =
         jsm_ent_n TA e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jsm_ent_x; jsm_ent_n] THENL
   [MP_TAC(SPECL [`a:int64`; `96 * e`; `8 * 6`; `3072`; `TA:num`; `s:x86state`]
      JSM_READ_BYTES_SUB);
    MP_TAC(SPECL [`a:int64`; `96 * e + 48`; `8 * 6`; `3072`; `TA:num`;
                  `s:x86state`] JSM_READ_BYTES_SUB)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[ARITH_RULE `8 * 96 * e = 768 * e /\ 8 * 8 * 6 = 384 /\
                          8 * (96 * e + 48) = 768 * e + 384`]);;

let JSM_WORDNUM_CONV = ONCE_DEPTH_CONV(fun t ->
  if is_comb t && rator t = `word:num->int64` then RAND_CONV NUM_REDUCE_CONV t
  else failwith "JSM_WORDNUM_CONV");;

(* The reads of entry e of the bytes tav at base, from the fact th. *)

let JSM_ENT_RULE base sv tav e th =
  CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC
            REWRITE_CONV[WORD_ADD_0])
   (CONV_RULE JSM_WORDNUM_CONV
     (MP (SPECL [base; sv; tav; mk_small_numeral e] JSM_ENT_READ)
         (CONJ th (ARITH_RULE(mk_binop `(<):num->num->bool`
                     (mk_small_numeral e) `32`)))));;

let JSM_ENT_FACTS_TAC base sv (asl,w) =
  let tm = subst [base,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes (a,3072)) s = TA` in
  let th = snd(find (fun (_,th) -> concl th = tm) asl) in
  MAP_EVERY (fun e -> STRIP_ASSUME_TAC(JSM_ENT_RULE base sv `TA:num` e th))
   (0--31) (asl,w);;

(* The table's postcondition (the tuple and the bounds) in terms of TA. *)

let JSM_TABLE_POST_TAC (asl,w) =
  let isent c = is_eq c &&
    (try let f = fst(strip_comb(rhs c)) in
         f = `jsm_ent_x` || f = `jsm_ent_n` with Failure _ -> false) in
  let eths = map snd (filter (fun (_,th) -> isent(concl th)) asl) in
  let is_target th =
    let c = concl th in
    (is_eq c &&
     (try fst(dest_const(fst(strip_comb(lhs c)))) = "p384_jsm_table"
      with Failure _ -> false)) ||
    (is_comb c && is_comb(rator c) && rator(rator c) = `(<):num->num->bool` &&
     rand c = `p_384` && not(isent c)) in
  RULE_ASSUM_TAC(fun th -> if is_target th then REWRITE_RULE eths th else th)
   (asl,w);;

let JSM_SEL_BOUNDS_TAC d =
  let tm1 = subst [d,`D:num`]
   `!j. j < 32 ==> jsm_ent_x (jsm_selected TA D) j < p_384 /\
                   jsm_ent_n (jsm_selected TA D) j < p_384` in
  SUBGOAL_THEN tm1 ASSUME_TAC THENL
   [SIMP_TAC[JSM_SELECTED_ENT] THEN ASM_SIMP_TAC[JSM_IDX_LT]; ALL_TAC];;

let JSM_STATE_ABBREV_TAC p sv =
  MAP_EVERY (fun (nm,k) ->
    ABBREV_TAC(mk_eq(mk_var(nm^p,`:num`),
      vsubst [sv,`s:x86state`]
       (jsm_mrd `word_add stackpointer (word 1264):int64` k 48))))
   [("x",0);("n",48);("z",96);("l",144);("g",192)];;

let JSM_NEGM_EQ = prove
 (`!b. ((if b then word 18446744073709551615 else word 0):int64) =
       word 18446744073709551615 <=> b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN CONV_TAC WORD_REDUCE_CONV);;

let JSM_EXPAND_ABBREV_TAC tm (asl,w) =
  let th = snd(find (fun (_,th) -> let c = concl th in is_eq c && rhs c = tm &&
                       is_comb(lhs c) && fst(strip_comb(lhs c)) = `(MOD)`) asl) in
  SUBST1_TAC(SYM th) (asl,w);;

let jsm_windows_ilist k =
  [jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; mk_small_numeral k] @
  map (fun kk -> jsm_mrd (jsm_rd `RDI`) kk 48) [0;48;96;144;192] @
  [jsm_mrd (jsm_rd `RSI`) 0 3072; jsm_mrd (jsm_rd `RDX`) 0 32] @ jsm_main_tail;;

let JSM_MAIN_C_TAC =
  let exec = P384_JSCALARMUL_EXEC
  and bfm = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] in
  ENSURES_INIT_TAC "s0" THEN
  (*** digits ***)
  X86_STEPS_TAC exec (1--2) THEN
  JSM_MAIN_CALL_TAC (bfm P384_JSCALARMUL_DIGITS)
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_mrd (jsm_rd `RSI`) 0 48] @ jsm_main_tail) THEN
  JSM_FACT_TAC
   `read (memory :> bytes (word_add stackpointer (word 1144),64)) s4 =
    jsm_dpre (jsm_u n) 64`
   (fun th -> ASSUME_TAC(JSM_SUBREAD_RULE th 32 32) THEN
              ASSUME_TAC(JSM_SUBREAD_RULE th 0 32)) THEN
  ABBREV_TAC `D1 = (jsm_dpre (jsm_u n) 64 DIV 2 EXP (8 * 32)) MOD 2 EXP (8 * 32)` THEN
  ABBREV_TAC `D0 = (jsm_dpre (jsm_u n) 64 DIV 2 EXP (8 * 0)) MOD 2 EXP (8 * 32)` THEN
  (*** table ***)
  X86_STEPS_TAC exec (5--8) THEN
  JSM_MAIN_CALL_TAC (bfm P384_JSCALARMUL_TABLE)
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; jsm_rd `RCX`;
     jsm_mrd (jsm_rd `RSI`) 0 48; jsm_mrd (jsm_rd `RSI`) 48 48;
     jsm_mrd (jsm_rd `RSI`) 96 48] @ jsm_main_tail) THEN
  ABBREV_TAC `TA = read (memory :> bytes (word_add stackpointer (word 1520),3072)) s10` THEN
  ABBREV_TAC `f = read (memory :> bytes (word_add stackpointer (word 1208),8 * 6)) s10` THEN
  JSM_ENT_FACTS_TAC `word_add stackpointer (word 1520):int64` `s10:x86state` THEN
  JSM_TABLE_POST_TAC THEN
  SUBGOAL_THEN `!e. e < 32 ==> jsm_ent_x TA e < p_384 /\ jsm_ent_n TA e < p_384`
  ASSUME_TAC THENL [CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (*** planes ***)
  X86_STEPS_TAC exec (11--12) THEN
  JSM_MAIN_CALL_TAC P384_JSCALARMUL_PLANES
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_mrd (jsm_rd `RSI`) 0 3072] @ jsm_main_tail) THEN
  (*** select of digits 32 .. 63 ***)
  X86_STEPS_TAC exec (15--17) THEN
  JSM_MAIN_CALL_TAC P384_JSCALARMUL_SELECT
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; `TA:num`;
     jsm_mrd (jsm_rd `RDX`) 0 32] @ jsm_main_tail) THEN
  JSM_SEL_BOUNDS_TAC `D1:num` THEN
  SUBGOAL_THEN `!j. j < 31 ==> jsm_ent_n (jsm_selected TA D1) j < p_384`
  ASSUME_TAC THENL [ASM_MESON_TAC[ARITH_RULE `j < 31 ==> j < 32`]; ALL_TAC] THEN
  SUBGOAL_THEN `jsm_ent_x (jsm_selected TA D1) 31 < p_384 /\
                jsm_ent_n (jsm_selected TA D1) 31 < p_384 /\ 1 < p_384`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `31 < 32`]; ASM_MESON_TAC[ARITH_RULE `31 < 32`];
      REWRITE_TAC[p_384] THEN ARITH_TAC];
    ALL_TAC] THEN
  JSM_FACT_TAC `read (memory :> bytes (word_add stackpointer (word 1520),3072)) s19 =
                jsm_selected TA D1`
   (fun th -> STRIP_ASSUME_TAC(JSM_ENT_RULE `word_add stackpointer (word 1520):int64`
      `s19:x86state` `jsm_selected TA D1` 31 th)) THEN
  (*** start ***)
  X86_STEPS_TAC exec (20--22) THEN
  JSM_MAIN_CALL_TAC (bfm P384_JSCALARMUL_START)
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`;
     jsm_mrd (jsm_rd `RSI`) 0 48; jsm_mrd (jsm_rd `RSI`) 48 48;
     jsm_mrd (jsm_rd `RDX`) 0 48] @ jsm_main_tail) THEN
  ABBREV_TAC `l0 = read (memory :> bytes (word_add stackpointer (word 1408),8 * 6)) s24` THEN
  ABBREV_TAC `g0 = read (memory :> bytes (word_add stackpointer (word 1456),8 * 6)) s24` THEN
  (*** windows 62 .. 32 ***)
  X86_STEPS_TAC exec (25--28) THEN
  JSM_MAIN_CALL_TAC (bfm P384_JSCALARMUL_WINDOWS) (jsm_windows_ilist 31) THEN
  JSM_STATE_ABBREV_TAC "1" `s30:x86state` THEN
  (*** select of digits 0 .. 31 ***)
  X86_STEPS_TAC exec (31--33) THEN
  JSM_MAIN_CALL_TAC P384_JSCALARMUL_SELECT
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; `TA:num`;
     jsm_mrd (jsm_rd `RDX`) 0 32] @ jsm_main_tail) THEN
  JSM_SEL_BOUNDS_TAC `D0:num` THEN
  SUBGOAL_THEN `!j. j < 32 ==> jsm_ent_n (jsm_selected TA D0) j < p_384`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  (*** windows 31 .. 0 ***)
  X86_STEPS_TAC exec (36--39) THEN
  JSM_MAIN_CALL_TAC (bfm P384_JSCALARMUL_WINDOWS) (jsm_windows_ilist 32) THEN
  JSM_STATE_ABBREV_TAC "2" `s41:x86state` THEN
  (*** end ***)
  X86_STEPS_TAC exec (42--45) THEN
  JSM_MAIN_CALL_TAC (bfm P384_JSCALARMUL_END)
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; jsm_rd `RCX`;
     jsm_mrd (jsm_rd `RSI`) 0 48; jsm_mrd (jsm_rd `RSI`) 48 48;
     jsm_mrd (jsm_rd `RSI`) 96 48; jsm_mrd (jsm_rd `RDX`) 0 48] @
    jsm_main_tail) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  (*** the mathematics ***)
  RULE_ASSUM_TAC(REWRITE_RULE[JSM_NEGM_EQ]) THEN
  SUBGOAL_THEN
   `!j. j < 32 ==> limb 8 D1 j =
                   jsm_digit_byte ((jsm_u n DIV 2 EXP (6 * (32 + j))) MOD 64)`
  ASSUME_TAC THENL
   [JSM_EXPAND_ABBREV_TAC `D1:num` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC JSM_DPRE_BATCH THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < 32 ==> limb 8 D0 j =
                   jsm_digit_byte ((jsm_u n DIV 2 EXP (6 * (0 + j))) MOD 64)`
  ASSUME_TAC THENL
   [JSM_EXPAND_ABBREV_TAC `D0:num` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC JSM_DPRE_BATCH THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `P:(int#int)option` THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`P:(int#int)option`; `x:num`; `y:num`; `z:num`; `n:num`; `TA:num`; `f:num`;
    `D1:num`; `D0:num`; `l0:num`; `g0:num`; `x1:num`; `n1:num`; `z1:num`;
    `l1:num`; `g1:num`; `x2:num`; `n2:num`; `z2:num`; `l2:num`; `g2:num`;
    `read (memory :> bytes (word_add res (word 48),8 * 6)) s47`;
    `read (memory :> bytes (word_add res (word 96),8 * 6)) s47`] JSM_MAIN_MATH) THEN
  ASM_REWRITE_TAC[];;

let P384_JSCALARMUL_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer.
        ALL (nonoverlapping (stackpointer,7672))
            [(word pc,0x5541); (res,144); (scalar,48);
             (point,144)] /\
        nonoverlapping (res,144) (word pc,0x5541)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_tmc /\
                  read RIP s = word(pc + 0x11) /\
                  read RSP s = word_add stackpointer (word 1072) /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,6) s = n /\
                  bignum_triple_from_memory (point,6) s = xyz)
             (\s. read RIP s = word (pc + 0x2c7) /\
                  !P. P IN group_carrier p384_group /\
                      represents_plain_p384 P xyz
                      ==> represents_plain_p384
                            (group_pow p384_group P n)
                            (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,7672)])`,
  JSM_MAIN_INIT_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x8e` jsm_main_a THEN CONJ_TAC THENL
   [JSM_MAIN_A_TAC; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x125` jsm_main_b1 THEN CONJ_TAC THENL
   [JSM_MAIN_B1_TAC; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x1d4` jsm_main_b THEN CONJ_TAC THENL
   [JSM_MAIN_B2_TAC; JSM_MAIN_C_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The subroutine forms (standard and Windows ABI), after C4A's tactics of   *)
(* x86/proofs/utils/p384_scalarmulbase_common.ml (copied: the Windows entry  *)
(* saves rdi, rsi and xmm6-xmm15 and calls the standard entry).              *)
(* ------------------------------------------------------------------------- *)

let jsm_simd_frame k =
  let zmms =
    String.concat "; " (map (fun i -> "ZMM"^string_of_int i) (0--k)) in
  let fr = parse_term
   ("MAYCHANGE [RIP] ,,
     MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE [" ^ zmms ^ "] ,,
     MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]") in
  subst [fr,`MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`];;

let JSM_FRAME_WEAKEN_TAC th =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP th) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

let JSM_FRAME_WEAKEN_SAFE_TAC th =
  MP_TAC th THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

let JSM_WINDOWS_PRESERVE_TAC k =
  let ymmths = fst(chop_list (k - 5)
    [YMM6; YMM7; YMM8; YMM9; YMM10; YMM11; YMM12; YMM13; YMM14; YMM15]) in
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  MAP_EVERY (fun i ->
    ENSURES_PRESERVED_TAC ("init_xmm"^string_of_int i)
     (parse_term("ZMM"^string_of_int i^" :> bottomhalf :> bottomhalf")))
   (6--k) THEN
  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM ymmths) THEN
  MAP_EVERY (fun i ->
    GHOST_INTRO_TAC (mk_var("init_ymm"^string_of_int i,`:int256`))
     (mk_comb(`read:(x86state,int256)component->x86state->int256`,
              mk_const("YMM"^string_of_int i,[]))))
   (6--k) THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0";;

let JSM_WINDOWS_EPILOG_TAC k n =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  MAP_EVERY (fun i ->
    ABBREV_TAC(mk_eq(mk_var("ymm"^string_of_int i^"_epilog",`:int256`),
      list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                   [mk_const("YMM"^string_of_int i,[]); sv])))) (6--k);;

let JSM_WINDOWS_TAIL_TAC wexec k (n1,n2) =
  JSM_WINDOWS_EPILOG_TAC k n1 THEN
  X86_STEPS_TAC wexec ((n1+1)--n2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC;;

let jsm_windows_call_ilist off =
  [`read RDI s`; `read RSI s`; `read RDX s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `read(memory :> bytes(read RDX s,8 * 6)) s,
    read(memory :> bytes(word_add (read RDX s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read RDX s) (word 96),8 * 6)) s`;
   mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
   `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let JSM_WINDOWS_CORRECT_TAC (wtmc,wexec) (tmc,th) frame (k,off,n1,n2) =
  let subth = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
               (REWRITE_RULE[bignum_triple_from_memory] th) in
  REWRITE_TAC[fst wexec] THEN
  REPLICATE_TAC 6 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[bignum_triple_from_memory; WORD_RULE
    `word(8 * 6) = word 48 /\ word(16 * 6) = word 96`] THEN
  JSM_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  X86_SUBROUTINE_SIM_TAC (wtmc,wexec,off,tmc,subth)
    (jsm_windows_call_ilist off) n1 THEN
  JSM_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN CONV_TAC WORD_BLAST;;

(* ------------------------------------------------------------------------- *)
(* The standard ABI subroutine, first with the precise SIMD frame that the   *)
(* Windows wrapper needs.                                                    *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmul_noibt_goal =
 `!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7720),7720))
            [(word pc,LENGTH p384_jscalarmul_tmc); (scalar,48); (point,144)] /\
        ALL (nonoverlapping (res,144))
            [(word pc,LENGTH p384_jscalarmul_tmc);
             (word_sub stackpointer (word 7720),7728)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,6) s = n /\
                  bignum_triple_from_memory (point,6) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p384_group /\
                      represents_plain_p384 P xyz
                      ==> represents_plain_p384
                            (group_pow p384_group P n)
                            (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 7720),7720)])`;;

let P384_JSCALARMUL_NOIBT_SUBROUTINE_LEMMA = time prove
 (jsm_simd_frame 15 p384_jscalarmul_noibt_goal,
  REWRITE_TAC[fst P384_JSCALARMUL_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_JSCALARMUL_EXEC
   (REWRITE_RULE[fst P384_JSCALARMUL_EXEC] P384_JSCALARMUL_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 7720);;

let P384_JSCALARMUL_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7720),7720))
            [(word pc,LENGTH p384_jscalarmul_tmc); (scalar,48); (point,144)] /\
        ALL (nonoverlapping (res,144))
            [(word pc,LENGTH p384_jscalarmul_tmc);
             (word_sub stackpointer (word 7720),7728)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,6) s = n /\
                  bignum_triple_from_memory (point,6) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p384_group /\
                      represents_plain_p384 P xyz
                      ==> represents_plain_p384
                            (group_pow p384_group P n)
                            (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 7720),7720)])`,
  JSM_FRAME_WEAKEN_TAC P384_JSCALARMUL_NOIBT_SUBROUTINE_LEMMA);;

(* ------------------------------------------------------------------------- *)
(* The subroutine with the IBT instruction; the Windows ABI version: the     *)
(* entry saves rdi, rsi and xmm6-xmm15, calls the standard entry (at 0x9f of *)
(* the trimmed code) and restores them.                                      *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMUL_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7720),7720))
            [(word pc,LENGTH p384_jscalarmul_mc); (scalar,48); (point,144)] /\
        ALL (nonoverlapping (res,144))
            [(word pc,LENGTH p384_jscalarmul_mc);
             (word_sub stackpointer (word 7720),7728)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,6) s = n /\
                  bignum_triple_from_memory (point,6) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p384_group /\
                      represents_plain_p384 P xyz
                      ==> represents_plain_p384
                            (group_pow p384_group P n)
                            (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 7720),7720)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE P384_JSCALARMUL_NOIBT_SUBROUTINE_CORRECT));;

let p384_jscalarmul_windows_mc = define_from_elf "p384_jscalarmul_windows_mc"
      "x86/p384/p384_jscalarmul.obj";;

let p384_jscalarmul_windows_tmc = define_trimmed "p384_jscalarmul_windows_tmc" p384_jscalarmul_windows_mc;;

let WINDOWS_P384_JSCALARMUL_EXEC = X86_MK_EXEC_RULE p384_jscalarmul_windows_tmc;;

let P384_JSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7912),7912))
            [(word pc,LENGTH p384_jscalarmul_windows_tmc); (scalar,48); (point,144)] /\
        ALL (nonoverlapping (res,144))
            [(word pc,LENGTH p384_jscalarmul_windows_tmc);
             (word_sub stackpointer (word 7912),7920)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,6) s = n /\
                  bignum_triple_from_memory (point,6) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p384_group /\
                      represents_plain_p384 P xyz
                      ==> represents_plain_p384
                            (group_pow p384_group P n)
                            (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 7912),7912)])`,
  JSM_WINDOWS_CORRECT_TAC
   (p384_jscalarmul_windows_tmc,WINDOWS_P384_JSCALARMUL_EXEC)
   (p384_jscalarmul_tmc,P384_JSCALARMUL_NOIBT_SUBROUTINE_LEMMA)
   7912 (15,0x9f,18,32));;

let P384_JSCALARMUL_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7912),7912))
            [(word pc,LENGTH p384_jscalarmul_windows_mc); (scalar,48); (point,144)] /\
        ALL (nonoverlapping (res,144))
            [(word pc,LENGTH p384_jscalarmul_windows_mc);
             (word_sub stackpointer (word 7912),7920)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmul_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,6) s = n /\
                  bignum_triple_from_memory (point,6) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p384_group /\
                      represents_plain_p384 P xyz
                      ==> represents_plain_p384
                            (group_pow p384_group P n)
                            (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 7912),7912)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE P384_JSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof (after C4A's proof of               *)
(* p384_jscalarmulbase): the field operations, the routines of the blob      *)
(* (each simulated from its entry to its return, the calls by the callees'   *)
(* safety theorems), the main code, the subroutine and Windows forms.        *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(* The cores of the local fused routines and of the copies of
   bignum_half_p384, bignum_triple_p384 and bignum_optneg_p384 (which have no
   safety theorems of their own). *)

let jsm_kernel_signature outs ins =
  (map (fun v -> (v, "uint64_t[static 6]", "false")) outs @
   map (fun v -> (v, "uint64_t[static 6]", "true")) ins,
   "void",
   map (fun v -> (v, "6", 8)) ins,
   map (fun v -> (v, "6", 8)) outs,
   []);;

let JSM_CORE_SAFE signature coreth exec =
  let spec,pub = mk_safety_spec ~keep_maychanges:true signature coreth exec in
  prove(spec, PROVE_SAFETY_SPEC_TAC ~public_vars:pub exec);;

let P384_JSCALARMUL_DOT_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"; "u"; "v"])
  P384_JSCALARMUL_DOT_CORE P384_JSCALARMUL_DOT_EXEC;;

let P384_JSCALARMUL_DOTSQ_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"; "u"])
  P384_JSCALARMUL_DOTSQ_CORE P384_JSCALARMUL_DOTSQ_EXEC;;

let P384_JSCALARMUL_SQR2DOT_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"; "u"])
  P384_JSCALARMUL_SQR2DOT_CORE P384_JSCALARMUL_SQR2DOT_EXEC;;

let P384_JSCALARMUL_SQRPLUS_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"])
  P384_JSCALARMUL_SQRPLUS_CORE P384_JSCALARMUL_SQRPLUS_EXEC;;

let P384_JSCALARMUL_NEGSQR_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"])
  P384_JSCALARMUL_NEGSQR_CORE P384_JSCALARMUL_NEGSQR_EXEC;;

let P384_JSCALARMUL_LAZYADD_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"])
  P384_JSCALARMUL_LAZYADD_CORE P384_JSCALARMUL_LAZYADD_EXEC;;

let P384_JSCALARMUL_HALF_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_half_p384" subroutine_signatures)
  BIGNUM_HALF_P384_CORRECT BIGNUM_HALF_P384_EXEC;;

let P384_JSCALARMUL_TRIPLE_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_triple_p384" subroutine_signatures)
  BIGNUM_TRIPLE_P384_CORRECT BIGNUM_TRIPLE_P384_EXEC;;

let P384_JSCALARMUL_OPTNEG_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_optneg_p384" subroutine_signatures)
  BIGNUM_OPTNEG_P384_CORRECT BIGNUM_OPTNEG_P384_EXEC;;

(* The forms with the return, sharpened to exclude the SIMD registers as for
   correctness: the statement for code mc with output z, the C arguments
   args (z first), the pointer inputs xs and the frame below the return
   address (0 for none) with the registers saved there. *)

let jsm_call_safe_stmt mc args xs frame =
  let v s = mk_var(s,`:int64`) in
  let argv = map v args and pub = map v (xs @ ["z"]) in
  let fty = itlist (fun _ t -> mk_fun_ty `:int64` t) pub
             `:num->int64->int64->(uarch_event)list` in
  let fev = mk_var("f_events",fty) in
  let sp = if frame = 0 then `stackpointer:int64`
           else subst [mk_small_numeral frame,`n:num`]
                  `word_sub stackpointer (word n):int64` in
  let fr = mk_small_numeral frame and fr8 = mk_small_numeral (frame + 8) in
  let rd = mk_list(map (fun x -> mk_pair(x,`48`)) pub @
                   [mk_pair(sp,if frame = 0 then `8` else fr8)],`:int64#num`)
  and wr = mk_list([mk_pair(v "z",`48`)] @
                   (if frame = 0 then [] else [mk_pair(sp,fr)]),`:int64#num`) in
  let mchg =
    if frame = 0 then `MAYCHANGE [memory :> bignum(z,6)]`
    else subst [sp,`a:int64`; fr,`n:num`]
           `MAYCHANGE [memory :> bytes(z,8 * 6); memory :> bytes(a,n)]` in
  let tm = subst [mc,`mc:byte list`;
                  mk_list(argv,`:int64`),`args:int64 list`;
                  list_mk_comb(fev,pub @ [`pc:num`; sp; `returnaddress:int64`]),
                  `fev:(uarch_event)list`;
                  rd,`rd:(int64#num)list`; wr,`wr:(int64#num)list`;
                  mchg,`mchg:x86state->x86state->bool`]
   `ensures x86
     (\s. bytes_loaded s (word pc) mc /\
          read RIP s = word pc /\
          read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          C_ARGUMENTS args s /\
          read events s = e)
     (\s. read RIP s = returnaddress /\
          read RSP s = word_add stackpointer (word 8) /\
          (exists e2.
             read events s = APPEND e2 e /\
             e2 = fev /\
             memaccess_inbounds e2 rd wr))
     (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, mchg)` in
  let ant =
    if frame = 0 then
      subst [mc,`mc:byte list`]
       `nonoverlapping (word pc:int64,LENGTH (mc:byte list)) (z:int64,8 * 6) /\
        nonoverlapping (stackpointer:int64,8) (z,8 * 6)`
    else
      let ins = mk_list(mk_pair(mk_comb(`word:num->int64`,`pc:num`),
                                mk_comb(`LENGTH:byte list->num`,mc)) ::
                        map (fun x -> mk_pair(v x,`8 * 6`)) xs,`:int64#num`) in
      subst [ins,`ins:(int64#num)list`; sp,`a:int64`; fr8,`n:num`;
             mc,`mc:byte list`]
       `ALL (nonoverlapping (a,n)) ins /\
        ALL (nonoverlapping (z:int64,8 * 6))
            [(word pc,LENGTH (mc:byte list)); (a,n)]` in
  mk_exists(fev,list_mk_forall(`e:(uarch_event)list`::argv @
     [`pc:num`; `stackpointer:int64`; `returnaddress:int64`],
     mk_imp(ant,tm)));;

let JSM_SHARP_STACK_SAFE stmt (tmc,safeth,regs,stk) =
  X86_SIMD_SHARPEN_RULE (ASSUME stmt)
   (X86_PROMOTE_RETURN_STACK_TAC tmc safeth regs stk THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

let JSM_SHARP_NOSTACK_SAFE stmt (tmc,safeth) =
  X86_SIMD_SHARPEN_RULE (ASSUME stmt)
   (X86_PROMOTE_RETURN_NOSTACK_TAC tmc safeth THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

let JSM_MUL_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `bignum_mul_p384_tmc` ["z";"x";"y"] ["x";"y"] 96)
  (bignum_mul_p384_tmc,BIGNUM_MUL_P384_SAFE,jsm_all6,96);;
let JSM_SQR_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `bignum_sqr_p384_tmc` ["z";"x"] ["x"] 96)
  (bignum_sqr_p384_tmc,BIGNUM_SQR_P384_SAFE,jsm_all6,96);;
let JSM_ADD_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_add_p384_tmc` ["z";"x";"y"] ["x";"y"] 0)
  (bignum_add_p384_tmc,BIGNUM_ADD_P384_SAFE);;
let JSM_SUB_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_sub_p384_tmc` ["z";"x";"y"] ["x";"y"] 0)
  (bignum_sub_p384_tmc,BIGNUM_SUB_P384_SAFE);;
let JSM_NEG_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_neg_p384_tmc` ["z";"x"] ["x"] 0)
  (bignum_neg_p384_tmc,BIGNUM_NEG_P384_SAFE);;
let JSM_HALF_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_half_p384_tmc` ["z";"x"] ["x"] 0)
  (bignum_half_p384_tmc,P384_JSCALARMUL_HALF_CORE_SAFE);;
let JSM_TRIPLE_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `bignum_triple_p384_tmc` ["z";"x"] ["x"] 8)
  (bignum_triple_p384_tmc,P384_JSCALARMUL_TRIPLE_CORE_SAFE,`[RBX]`,8);;
let JSM_OPTNEG_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_optneg_p384_tmc` ["z";"q";"x"] ["x"] 0)
  (bignum_optneg_p384_tmc,P384_JSCALARMUL_OPTNEG_CORE_SAFE);;
let JSM_DOT_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p384_jscalarmul_dot_mc` ["z";"x";"y";"u";"v"]
     ["x";"y";"u";"v"] 224)
  (p384_jscalarmul_dot_mc,P384_JSCALARMUL_DOT_CORE_SAFE,jsm_all6,224);;
let JSM_DOTSQ_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p384_jscalarmul_dotsq_mc` ["z";"x";"y";"u"]
     ["x";"y";"u"] 224)
  (p384_jscalarmul_dotsq_mc,P384_JSCALARMUL_DOTSQ_CORE_SAFE,jsm_all6,224);;
let JSM_SQR2DOT_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p384_jscalarmul_sqr2dot_mc` ["z";"x";"y";"u"]
     ["x";"y";"u"] 224)
  (p384_jscalarmul_sqr2dot_mc,P384_JSCALARMUL_SQR2DOT_CORE_SAFE,jsm_all6,224);;
let JSM_SQRPLUS_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p384_jscalarmul_sqrplus_mc` ["z";"x";"y"] ["x";"y"] 224)
  (p384_jscalarmul_sqrplus_mc,P384_JSCALARMUL_SQRPLUS_CORE_SAFE,jsm_all6,224);;
let JSM_NEGSQR_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p384_jscalarmul_negsqr_mc` ["z";"x"] ["x"] 104)
  (p384_jscalarmul_negsqr_mc,P384_JSCALARMUL_NEGSQR_CORE_SAFE,jsm_all6,104);;
let JSM_LAZYADD_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p384_jscalarmul_lazyadd_mc` ["z";"x";"y"] ["x";"y"] 8)
  (p384_jscalarmul_lazyadd_mc,P384_JSCALARMUL_LAZYADD_CORE_SAFE,`[RBX]`,8);;

(* ------------------------------------------------------------------------- *)
(* The routines of the blob: simulated from the entry to the return, each    *)
(* call by its callee's safety theorem (after C4A's C4_SAFE_ROUTINE_TAC).    *)
(* ------------------------------------------------------------------------- *)

let jsm_safe_rd r =
  mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,r),
          `s:x86state`);;

(* A call of a callee: a field operation, a sub-blob at offset off (pc
   argument pc + off), or a routine of the blob (offset 0, pc argument pc). *)

let JSM_SAFE_CALL_TAC (mc,exec) (off,blob,subtmc) args allowed assump_name n =
  REMOVE_THEN assump_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (mc,exec,(if blob then 0 else off),subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [(if blob then `pc:num`
         else mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off));
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) n
    THENL [EXISTS_E2_TAC(ref allowed);
           LABEL_TAC assump_name safety_th]);;

let jsm_rd3 = map jsm_safe_rd [`RDI`; `RSI`; `RDX`]
and jsm_rd2 = map jsm_safe_rd [`RDI`; `RSI`];;

let jsm_field_safe_callees =
  [jsm_rel_mul,false,bignum_mul_p384_tmc,JSM_MUL_SAFE_TH,"H_MUL_SAFE",jsm_rd3;
   jsm_rel_sqr,false,bignum_sqr_p384_tmc,JSM_SQR_SAFE_TH,"H_SQR_SAFE",jsm_rd2;
   jsm_rel_add,false,bignum_add_p384_tmc,JSM_ADD_SAFE_TH,"H_ADD_SAFE",jsm_rd3;
   jsm_rel_sub,false,bignum_sub_p384_tmc,JSM_SUB_SAFE_TH,"H_SUB_SAFE",jsm_rd3;
   jsm_rel_neg,false,bignum_neg_p384_tmc,JSM_NEG_SAFE_TH,"H_NEG_SAFE",jsm_rd2;
   jsm_rel_half,false,bignum_half_p384_tmc,JSM_HALF_SAFE_TH,"H_HALF_SAFE",jsm_rd2;
   jsm_rel_triple,false,bignum_triple_p384_tmc,JSM_TRIPLE_SAFE_TH,"H_TRIPLE_SAFE",
     jsm_rd2;
   jsm_rel_optneg,false,bignum_optneg_p384_tmc,JSM_OPTNEG_SAFE_TH,"H_OPTNEG_SAFE",
     jsm_rd3;
   jsm_rel_dot,false,p384_jscalarmul_dot_mc,JSM_DOT_SAFE_TH,"H_DOT_SAFE",
     jsm_rd3 @ map jsm_safe_rd [`RCX`; `R8`];
   jsm_rel_dotsq,false,p384_jscalarmul_dotsq_mc,JSM_DOTSQ_SAFE_TH,"H_DOTSQ_SAFE",
     jsm_rd3 @ [jsm_safe_rd `RCX`];
   jsm_rel_sqr2dot,false,p384_jscalarmul_sqr2dot_mc,JSM_SQR2DOT_SAFE_TH,
     "H_SQR2DOT_SAFE",jsm_rd3 @ [jsm_safe_rd `RCX`];
   jsm_rel_sqrplus,false,p384_jscalarmul_sqrplus_mc,JSM_SQRPLUS_SAFE_TH,
     "H_SQRPLUS_SAFE",jsm_rd3;
   jsm_rel_negsqr,false,p384_jscalarmul_negsqr_mc,JSM_NEGSQR_SAFE_TH,
     "H_NEGSQR_SAFE",jsm_rd2;
   jsm_rel_lazyadd,false,p384_jscalarmul_lazyadd_mc,JSM_LAZYADD_SAFE_TH,
     "H_LAZYADD_SAFE",jsm_rd3];;

let JSM_SAFE_RUN_TAC exec calls stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = jsm_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

(* The safety statement of a routine from its correctness goal: only the
   arguments argv (public: pointers and counts), pc, stackpointer and
   returnaddress quantified, the antecedents on them kept, the value facts of
   the precondition dropped and the events added, the readable and writable
   regions rd, wr. *)

let jsm_safe_of_goal_priv goal argv priv rd wr =
  let vars,body = strip_forall goal in
  let ant,ens = dest_imp body in
  let allv = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`] in
  let ants = filter (fun c -> subset (frees c) (allv @ priv)) (conjuncts ant) in
  let _,[x86tm;pre;post;frame] = strip_comb ens in
  let sv,prebody = dest_abs pre in
  let keep c =
    (try fst(dest_const(fst(strip_comb c))) = "bytes_loaded" ||
         fst(dest_const(fst(strip_comb c))) = "C_ARGUMENTS"
     with Failure _ -> false) ||
    (is_eq c &&
     (let l = lhs c in
      l = mk_comb(`read RIP`,sv) || l = mk_comb(`read RSP`,sv) ||
      l = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                       [`memory :> bytes64 stackpointer`; sv]))) in
  let keep c = keep c ||
    (is_eq c && mem (rhs c) argv &&
     (match lhs c with
        Comb(Comb(Const("read",_),r),s') -> s' = sv && is_const r
      | _ -> false)) ||
    (is_eq c && subset (frees c) (sv::allv @ priv) &&
     (match lhs c with
        Comb(Comb(Const("read",_),r),s') -> s' = sv && is_const r
      | _ -> false)) in
  let precs = filter keep (conjuncts prebody) in
  let ev = `e:(uarch_event)list` in
  let pre' = mk_abs(sv,list_mk_conj(precs @
               [mk_eq(mk_comb(`read events`,sv),ev)])) in
  let fev = mk_var("f_events",
     itlist (fun v t -> mk_fun_ty (type_of v) t) allv `:(uarch_event)list`) in
  let post' = mk_abs(sv,subst
    [list_mk_comb(fev,allv),`fev:(uarch_event)list`;
     rd,`rd:(int64#num)list`; wr,`wr:(int64#num)list`]
    (vsubst [sv,`s:x86state`]
     `read RIP s = returnaddress /\
      read RSP s = word_add stackpointer (word 8) /\
      (exists e2.
         read events s = APPEND e2 e /\
         e2 = fev /\
         memaccess_inbounds e2 rd wr)`)) in
  let ens' = list_mk_comb(`ensures:(x86state->x86state->bool)->(x86state->bool)->(x86state->bool)->(x86state->x86state->bool)->bool`,
                          [x86tm;pre';post';frame]) in
  mk_exists(fev,list_mk_forall(ev::argv @ priv @
    [`pc:num`; `stackpointer:int64`; `returnaddress:int64`],
    mk_imp(list_mk_conj ants,ens')));;

let jsm_safe_of_goal goal argv rd wr = jsm_safe_of_goal_priv goal argv [] rd wr;;

let jsm_frame_regions d rds wrs =
  let sub = subst [mk_small_numeral d,`d:num`; mk_small_numeral (d + 8),`d8:num`] in
  mk_list(rds @ [sub `(word_sub stackpointer (word d),d8):int64#num`],
          `:int64#num`),
  mk_list(wrs @ [sub `(word_sub stackpointer (word d),d):int64#num`],
          `:int64#num`);;

(* The memaccess_inbounds part of DISCHARGE_SAFETY_PROPERTY_TAC in linear
   time, for the long traces of routines with many calls (the table): the
   library tactic tries every callee's memaccess_inbounds assumption, after
   ASM_REWRITE_TAC, at every APPEND of the trace, which is quadratic in the
   number of calls. Here the trace is split along its APPENDs and CONSes,
   each callee trace is matched directly with its callee's assumption
   (expanded by its e2 equation) and the concrete events are discharged as
   by the library; anything else is left to the library tactic. *)

let JSM_MEMACCESS_FAST_TAC : tactic =
  fun (asl,w) ->
    let evty = `:(uarch_event)list` in
    let is_mi tm = try name_of(fst(strip_comb tm)) = "memaccess_inbounds"
                   with Failure _ -> false in
    let eqs = mapfilter (fun (_,th) -> let c = concl th in
        if is_eq c && is_var(lhs c) && type_of(lhs c) = evty then th
        else failwith "") asl in
    let mas = mapfilter (fun (_,th) -> if is_mi(concl th) then th
        else failwith "") asl in
    let expand th =
      let v = rand(rator(rator(concl th))) in
      try let eq = find (fun e -> lhs(concl e) = v) eqs in SUBS [eq] th
      with Failure _ -> th in
    let table = map (fun th -> let th' = expand th in
                      rand(rator(rator(concl th'))),th') mas in
    let callee_tac th =
      (MP_TAC th THEN MATCH_MP_TAC MEMACCESS_INBOUNDS_MEM THEN
       REWRITE_TAC[ALL; MEM] THEN NO_TAC) ORELSE
      (MP_TAC th THEN MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
       DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) in
    let concrete_tac =
      (DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE
      DISCHARGE_MEMACCESS_INBOUNDS_TAC in
    let rec mi_tac (asl,w) =
      let t = rand(rator(rator w)) in
      let tac =
        match filter (fun (t',_) -> aconv t' t) table with
          (_,th)::_ -> callee_tac th ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC
        | [] ->
        if is_list t then concrete_tac
        else if (try fst(dest_const(fst(strip_comb t))) = "APPEND"
                 with Failure _ -> false) then
          GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_APPEND] THEN
          CONJ_TAC THENL [mi_tac; mi_tac]
        else if is_cons t then
          GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
          CONJ_TAC THENL [concrete_tac; mi_tac]
        else DISCHARGE_MEMACCESS_INBOUNDS_TAC in
      tac (asl,w) in
    (REWRITE_TAC[CONJUNCT1 APPEND; APPEND_NIL] THEN mi_tac) (asl,w);;

let JSM_DISCHARGE_SAFETY_TAC =
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
  W(fun (asl,w) ->
    (if is_conj w then CONJ_TAC THENL [FULL_UNIFY_F_EVENTS_TAC; ALL_TAC]
     else ALL_TAC) THEN
    JSM_MEMACCESS_FAST_TAC);;

(* The proof for a routine of the blob with public arguments argv, the frame
   below the return address and the callees (as in jsm_field_safe_callees),
   with the given final discharge. *)

let JSM_SAFE_ROUTINE_GEN_TAC dischargetac argv frame callees =
  let mc = p384_jscalarmul_routines_mc
  and exec = P384_JSCALARMUL_ROUTINES_EXEC in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let allowed = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`] in
  let calls = map (fun (off,blob,tmc,_,nm,args) ->
      entry off, JSM_SAFE_CALL_TAC (mc,exec) (off,blob,tmc) args allowed nm)
      callees in
  let fbody = list_mk_comb(mk_var("f_ev_body",
                  itlist (fun v t -> mk_fun_ty (type_of v) t) allowed
                    `:(uarch_event)list`),
                argv @ [`pc:num`;
                        subst [mk_small_numeral frame,`n:num`]
                          `word_sub stackpointer (word n):int64`;
                        `returnaddress:int64`]) in
  MAP_EVERY (fun (_,_,_,th,nm,_) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm)
    callees THEN
  CONCRETIZE_F_EVENTS_TAC (list_mk_abs(allowed,fbody)) THEN
  META_EXISTS_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_SAFE_RUN_TAC exec calls `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  dischargetac;;

let JSM_SAFE_ROUTINE_TAC = JSM_SAFE_ROUTINE_GEN_TAC DISCHARGE_SAFETY_PROPERTY_TAC;;

let jsm_reg48 v = mk_pair(mk_var(v,`:int64`),`48`);;

let P384_JSCALARMUL_CONJ_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_conj_depth
    ([mk_pair(`op:int64`,`96`); mk_pair(`om:int64`,`96`)] @
     map jsm_reg48 ["pu"; "pv"; "pk"; "pxc"; "pxq"; "pnq"])
    [mk_pair(`op:int64`,`96`); mk_pair(`om:int64`,`96`)] in
  jsm_safe_of_goal p384_jscalarmul_conj_goal
    [`op:int64`; `om:int64`; `pu:int64`; `pv:int64`; `pk:int64`; `pxc:int64`;
     `pxq:int64`; `pnq:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC
    [`op:int64`; `om:int64`; `pu:int64`; `pv:int64`; `pk:int64`; `pxc:int64`;
     `pxq:int64`; `pnq:int64`] jsm_conj_depth jsm_field_safe_callees);;

let jsm_st240 = mk_pair(`st:int64`,`240`);;

let P384_JSCALARMUL_DBLTAN_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_dbltan_depth [jsm_st240] [jsm_st240] in
  jsm_safe_of_goal p384_jscalarmul_dbltan_goal [`st:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`] jsm_dbltan_depth jsm_field_safe_callees);;

let P384_JSCALARMUL_DBL_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_dbl_depth [jsm_st240] [jsm_st240] in
  jsm_safe_of_goal p384_jscalarmul_dbl_goal [`st:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`] jsm_dbl_depth jsm_field_safe_callees);;

let P384_JSCALARMUL_MADD_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_madd_depth
    [jsm_st240; jsm_reg48 "pxe"; jsm_reg48 "pne"] [jsm_st240] in
  jsm_safe_of_goal p384_jscalarmul_madd_goal
    [`st:int64`; `pxe:int64`; `pne:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`; `pxe:int64`; `pne:int64`] jsm_madd_depth
    jsm_field_safe_callees);;

let P384_JSCALARMUL_START_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_start_depth
    [jsm_st240; mk_pair(`pe:int64`,`96`); jsm_reg48 "pf"] [jsm_st240] in
  jsm_safe_of_goal p384_jscalarmul_start_goal
    [`st:int64`; `pe:int64`; `pf:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`; `pe:int64`; `pf:int64`] jsm_start_depth
    jsm_field_safe_callees);;

let P384_JSCALARMUL_END_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_end_depth
    [mk_pair(`res:int64`,`144`); jsm_st240; jsm_reg48 "pf"]
    [mk_pair(`res:int64`,`144`)] in
  jsm_safe_of_goal_priv p384_jscalarmul_end_goal
    [`res:int64`; `st:int64`; `pf:int64`] [`negm:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`res:int64`; `st:int64`; `pf:int64`] jsm_end_depth
    jsm_field_safe_callees);;

let jsm_rd8 = map jsm_safe_rd [`RDI`; `RSI`; `RDX`; `RCX`; `R8`; `R9`; `R10`; `R11`];;

let jsm_conj_safe_callee =
  [jsm_rel_conj,true,p384_jscalarmul_routines_mc,P384_JSCALARMUL_CONJ_SAFE,
   "H_CONJ_SAFE",jsm_rd8];;

let P384_JSCALARMUL_TABLE_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_table_depth
    [mk_pair(`tab:int64`,`3072`); mk_pair(`pt:int64`,`144`);
     mk_pair(`tmp:int64`,`3072`); jsm_reg48 "fp"]
    [mk_pair(`tab:int64`,`3072`); mk_pair(`tmp:int64`,`3072`); jsm_reg48 "fp"] in
  jsm_safe_of_goal p384_jscalarmul_table_goal
    [`tab:int64`; `pt:int64`; `tmp:int64`; `fp:int64`] rd wr,
  JSM_SAFE_ROUTINE_GEN_TAC JSM_DISCHARGE_SAFETY_TAC
    [`tab:int64`; `pt:int64`; `tmp:int64`; `fp:int64`]
    jsm_table_depth (jsm_field_safe_callees @ jsm_conj_safe_callee));;

(* window: the mask (rdx) is a private argument. *)

let P384_JSCALARMUL_WINDOW_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_window_depth
    [jsm_st240; mk_pair(`pe:int64`,`96`)] [jsm_st240] in
  jsm_safe_of_goal_priv
    (subst [`m:int64`,`word_neg(word(bitval b)):int64`]
       (snd(strip_forall p384_jscalarmul_window_goal)))
    [`st:int64`; `pe:int64`] [`m:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`; `pe:int64`] jsm_window_depth
   [jsm_rel_dbltan,true,p384_jscalarmul_routines_mc,P384_JSCALARMUL_DBLTAN_SAFE,
    "H_DBLTAN_SAFE",[jsm_safe_rd `RDI`];
    jsm_rel_dbl,true,p384_jscalarmul_routines_mc,P384_JSCALARMUL_DBL_SAFE,
    "H_DBL_SAFE",[jsm_safe_rd `RDI`];
    jsm_rel_madd,true,p384_jscalarmul_routines_mc,P384_JSCALARMUL_MADD_SAFE,
    "H_MADD_SAFE",jsm_rd3;
    jsm_rel_optneg,false,bignum_optneg_p384_tmc,JSM_OPTNEG_SAFE_TH,
    "H_OPTNEG_SAFE",jsm_rd3]);;

(* The byte transpositions and selrows: no calls; the SIMD values are
   simplified after each step as in their correctness proofs. *)

let JSM_SAFE_RUN_SIMD_TAC exec stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = jsm_state_num (asl,w) in
    (JSM_SIMD_STEPS_TAC exec [n+1] THEN loop) (asl,w) in
  loop;;

let JSM_SAFE_SIMD_TAC argv frame =
  let exec = P384_JSCALARMUL_ROUTINES_EXEC in
  let allowed = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`] in
  let sp = if frame = 0 then `stackpointer:int64`
           else subst [mk_small_numeral frame,`n:num`]
                  `word_sub stackpointer (word n):int64` in
  let fbody = list_mk_comb(mk_var("f_ev_body",
                  itlist (fun v t -> mk_fun_ty (type_of v) t) allowed
                    `:(uarch_event)list`),
                argv @ [`pc:num`; sp; `returnaddress:int64`]) in
  CONCRETIZE_F_EVENTS_TAC (list_mk_abs(allowed,fbody)) THEN
  META_EXISTS_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  (if frame = 0 then ALL_TAC else WORD_FORALL_OFFSET_TAC frame) THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_SAFE_RUN_SIMD_TAC exec `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let P384_JSCALARMUL_TRANSPOSEP_SAFE = time prove
 (let rd,wr = jsm_frame_regions 520
    [mk_pair(`src:int64`,`2992`); mk_pair(`dst:int64`,`512`)]
    [mk_pair(`dst:int64`,`512`)] in
  jsm_safe_of_goal p384_jscalarmul_transposeP_goal
    [`src:int64`; `dst:int64`] rd wr,
  JSM_SAFE_SIMD_TAC [`src:int64`; `dst:int64`] 520);;

let P384_JSCALARMUL_TRANSPOSES_SAFE = time prove
 (let rd,wr = jsm_frame_regions 520
    [mk_pair(`src:int64`,`512`); mk_pair(`dst:int64`,`2992`)]
    [mk_pair(`dst:int64`,`2992`)] in
  jsm_safe_of_goal p384_jscalarmul_transposeS_goal
    [`src:int64`; `dst:int64`] rd wr,
  JSM_SAFE_SIMD_TAC [`src:int64`; `dst:int64`] 520);;

let P384_JSCALARMUL_SELROWS_SAFE = time prove
 (jsm_safe_of_goal_priv p384_jscalarmul_selrows_goal
    [`src:int64`; `dst:int64`] [`c8:int256`; `c9:int256`]
    `[src,512; dst,512; stackpointer,8]:(int64#num)list`
    `[dst,512]:(int64#num)list`,
  JSM_SAFE_SIMD_TAC [`src:int64`; `dst:int64`] 0);;

let jsm_tp_callee =
  [jsm_rel_transposeP,true,p384_jscalarmul_routines_mc,
   P384_JSCALARMUL_TRANSPOSEP_SAFE,"H_TP_SAFE",
   [jsm_safe_rd `RSI`; jsm_safe_rd `RDI`]];;

let P384_JSCALARMUL_PLANES_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_planes_depth
    [mk_pair(`pl:int64`,`3072`); mk_pair(`tab:int64`,`3072`)]
    [mk_pair(`pl:int64`,`3072`)] in
  jsm_safe_of_goal p384_jscalarmul_planes_goal [`pl:int64`; `tab:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`pl:int64`; `tab:int64`] jsm_planes_depth jsm_tp_callee);;

let jsm_select_callees =
  [jsm_rel_selrows,true,p384_jscalarmul_routines_mc,
   P384_JSCALARMUL_SELROWS_SAFE,"H_SR_SAFE",
   [jsm_safe_rd `RSI`; jsm_safe_rd `RDI`; `read YMM8 s`; `read YMM9 s`];
   jsm_rel_transposeS,true,p384_jscalarmul_routines_mc,
   P384_JSCALARMUL_TRANSPOSES_SAFE,"H_TS_SAFE",
   [jsm_safe_rd `RSI`; jsm_safe_rd `RDI`]];;

let P384_JSCALARMUL_SELECT_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_select_depth
    [mk_pair(`out:int64`,`3072`); mk_pair(`pl:int64`,`3072`);
     mk_pair(`pd:int64`,`32`)]
    [mk_pair(`out:int64`,`3072`)] in
  jsm_safe_of_goal p384_jscalarmul_select_goal
    [`out:int64`; `pl:int64`; `pd:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`out:int64`; `pl:int64`; `pd:int64`] jsm_select_depth
    jsm_select_callees);;

(* The routines with loops: the event traces by ENUMERATEL over the loop
   (ENSURES_EVENTS_WHILE_UP2_TAC, after C4A's lookup and digits proofs). *)

let JSM_LOOP_COND_TAC k =
  let kn = mk_small_numeral k in
  W(fun (asl,w) ->
    let tm = find_term (fun t ->
      is_eq t && rand t = `0` &&
      (match lhand t with
         Comb(Const("val",_),Comb(Comb(Const(f,_),_),_)) ->
           f = "word_sub" || f = "word_add"
       | _ -> false)) w in
    let gl = subst [kn,`k:num`; tm,`t:bool`] `i < k ==> (t <=> i + 1 = k)` in
    let th = prove(mk_forall(`i:num`,gl),
      CONV_TAC EXPAND_CASES_CONV THEN
      CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV) in
    REWRITE_TAC[MP (SPEC `i:num` th)
                   (ASSUME(mk_binop `(<):num->num->bool` `i:num` kn))] THEN
    ASM_SIMP_TAC[ARITH_RULE(subst [kn,`k:num`]
      `i < k ==> (~(i + 1 = k) <=> i + 1 < k)`)]);;

let JSM_SAFE_COUNTER_TAC k =
  UNDISCH_TAC (mk_binop `(<):num->num->bool` `i:num` (mk_small_numeral k)) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let JSM_SAFE_BODY_FINISH_TAC k =
  REPEAT CONJ_TAC THEN
  FIRST [COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE;
         JSM_SAFE_COUNTER_TAC k THEN NO_TAC;
         DISCHARGE_SAFETY_PROPERTY_TAC];;

let jsm_loop_f_events argv frame kt =
  let allv = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`] in
  let sp = subst [mk_small_numeral frame,`n:num`]
             `word_sub stackpointer (word n):int64` in
  let args = argv @ [`pc:num`; sp; `returnaddress:int64`] in
  let fty extra = itlist (fun v t -> mk_fun_ty (type_of v) t) allv extra in
  let fpre = mk_var("f_ev_pre",fty `:(uarch_event)list`)
  and fpost = mk_var("f_ev_post",fty `:(uarch_event)list`)
  and fbody = mk_var("f_ev_body",fty `:num->(uarch_event)list`) in
  list_mk_abs(allv,
    mk_comb(mk_comb(`APPEND:(uarch_event)list->(uarch_event)list->(uarch_event)list`,
                    list_mk_comb(fpost,args)),
      mk_comb(mk_comb(`APPEND:(uarch_event)list->(uarch_event)list->(uarch_event)list`,
        mk_comb(mk_comb(`ENUMERATEL:num->(num->(uarch_event)list)->(uarch_event)list`,
                        kt),
                mk_abs(`i:num`,mk_comb(list_mk_comb(fbody,args),`i:num`)))),
        list_mk_comb(fpre,args))));;

let jsm_digits_safe_inv = `\i s.
  read RSP s = stackpointer /\
  read (memory :> bytes64 (word_add stackpointer (word 16))) s =
  returnaddress /\
  read (memory :> bytes64 (word_add stackpointer (word 8))) s = init_RBX /\
  read (memory :> bytes64 stackpointer) s = init_RBP /\
  read RDI s = out /\ read RSI s = word i`;;

let P384_JSCALARMUL_DIGITS_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_digits_depth
    [mk_pair(`out:int64`,`64`); jsm_reg48 "pu"] [mk_pair(`out:int64`,`64`)] in
  jsm_safe_of_goal p384_jscalarmul_digits_goal [`out:int64`; `pu:int64`] rd wr,
  let exec = P384_JSCALARMUL_ROUTINES_EXEC in
  let argv = [`out:int64`; `pu:int64`] in
  let pcoff k = mk_binop `(+):num->num->num` `pc:num`
                 (mk_small_numeral(jsm_rel_digits + k)) in
  CONCRETIZE_F_EVENTS_TAC (jsm_loop_f_events argv jsm_digits_depth `64`) THEN
  REPEAT META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC ([`e:(uarch_event)list`] @ argv @ [`pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC jsm_digits_depth THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `64` (pcoff jsm_loop_digits)
   (pcoff (jsm_jump_digits + 2)) jsm_digits_safe_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN X86_STEPS_TAC exec (1--21) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    JSM_LOOP_COND_TAC 64 THEN JSM_SAFE_BODY_FINISH_TAC 64;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC exec (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* windows: the loop over k windows, each calling window. *)

let jsm_windows_safe_inv = `\i s.
  read RSP s = word_add stackpointer (word 680) /\
  read (memory :> bytes64 (word_add stackpointer (word 720))) s =
  returnaddress /\
  read (memory :> bytes64 (word_add stackpointer (word 712))) s = init_RBX /\
  read (memory :> bytes64 (word_add stackpointer (word 704))) s = init_RBP /\
  read (memory :> bytes64 (word_add stackpointer (word 696))) s = init_R12 /\
  read (memory :> bytes64 (word_add stackpointer (word 688))) s = init_R13 /\
  read R14 s = init_R14 /\ read R15 s = init_R15 /\
  read RBX s = st /\ read RBP s = pa /\ read R12 s = pd /\
  read R13 s = word(k - i)`;;

let P384_JSCALARMUL_WINDOWS_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_windows_depth
    [jsm_st240; mk_pair(`pa:int64`,`3072`); mk_pair(`pd:int64`,`32`)]
    [jsm_st240] in
  jsm_safe_of_goal p384_jscalarmul_windows_goal
    [`st:int64`; `pa:int64`; `pd:int64`; `k:num`] rd wr,
  let exec = P384_JSCALARMUL_ROUTINES_EXEC
  and mc = p384_jscalarmul_routines_mc in
  let argv = [`st:int64`; `pa:int64`; `pd:int64`; `k:num`] in
  let allowed = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                        `i:num`] in
  let pcoff k = mk_binop `(+):num->num->num` `pc:num`
                 (mk_small_numeral(jsm_rel_windows + k)) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMUL_WINDOW_SAFE "H_WIN_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC (jsm_loop_f_events argv jsm_windows_depth `k:num`) THEN
  REPEAT META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC ([`e:(uarch_event)list`] @ argv @ [`pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC jsm_windows_depth THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `k:num` (pcoff jsm_loop_windows)
   (pcoff (jsm_jump_windows + 2)) jsm_windows_safe_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN X86_STEPS_TAC exec [1] THEN
    SUBGOAL_THEN `word_sub (word (k - i)) (word 1):int64 = word (k - 1 - i)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ONCE_REWRITE_TAC[ARITH_RULE `k - 1 - i = (k - i) - 1`] THEN
      MATCH_MP_TAC JSM_WORD_SUB1 THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `k - 1 - i < 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X86_STEPS_TAC exec (2--12) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP JSM_WIN_ADDR
      (ASSUME `k - 1 - i < 32`)]) THEN
    SUBGOAL_THEN `val(word (k - 1 - i):int64) = k - 1 - i` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    W(fun (asl,w) ->
      let fevs = filter (fun v -> let n = name_of v in
          String.length n > 5 && String.sub n 0 5 = "f_ev_") (frees w) in
      JSM_SAFE_CALL_TAC (mc,exec) (jsm_rel_window,true,mc)
        [jsm_safe_rd `RDI`; jsm_safe_rd `RSI`; jsm_safe_rd `RDX`]
        (allowed @ fevs) "H_WIN_SAFE" 13) THEN
    X86_STEPS_TAC exec (14--15) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST [ASM_SIMP_TAC[ARITH_RULE `i < k ==> (i < k - 1 <=> i + 1 < k)`] THEN
           COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC;
           AP_TERM_TAC THEN ASM_ARITH_TAC;
           DISCHARGE_SAFETY_PROPERTY_TAC];

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC exec (1--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main code: no loop, the calls of the routines by their safety         *)
(* theorems (the routines blob is at offset 729 of the trimmed code).        *)
(* ------------------------------------------------------------------------- *)

let JSM_MAIN_SAFE_CALL_TAC allowed args th_name n =
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p384_jscalarmul_tmc,P384_JSCALARMUL_EXEC,jsm_blob0 - 4,
       p384_jscalarmul_routines_mc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral(jsm_blob0 - 4));
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`])
      n THENL
     [EXISTS_E2_TAC(ref allowed); LABEL_TAC th_name safety_th]);;

let JSM_MAIN_SAFE_RUN_TAC =
  let exec = P384_JSCALARMUL_EXEC and rd = jsm_safe_rd in
  let allowed = [`scalar:int64`; `point:int64`; `res:int64`; `pc:num`;
                 `stackpointer:int64`] in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num`
              (mk_small_numeral(jsm_blob0 - 4 + off))) in
  let calls =
   [entry jsm_rel_digits,
      JSM_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`] "H_DG_SAFE";
    entry jsm_rel_table,
      JSM_MAIN_SAFE_CALL_TAC allowed
        [rd `RDI`; rd `RSI`; rd `RDX`; rd `RCX`] "H_TB_SAFE";
    entry jsm_rel_planes,
      JSM_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`] "H_PL_SAFE";
    entry jsm_rel_select,
      JSM_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`; rd `RDX`] "H_SE_SAFE";
    entry jsm_rel_start,
      JSM_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`; rd `RDX`] "H_ST_SAFE";
    entry jsm_rel_windows,
      (fun n (asl,w) ->
        let sv = mk_var("s"^string_of_int(n-1),`:x86state`) in
        let th = snd(find (fun (_,th) -> let c = concl th in
          is_eq c && lhs c = mk_comb(`read RCX`,sv)) asl) in
        let kt = rand(rhs(concl th)) in
        JSM_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`; rd `RDX`; kt]
          "H_WS_SAFE" n (asl,w));
    entry jsm_rel_end,
      JSM_MAIN_SAFE_CALL_TAC allowed
        [rd `RDI`; rd `RSI`; rd `RDX`; rd `RCX`] "H_EN_SAFE"] in
  JSM_SAFE_RUN_TAC exec calls `word(pc + 711):int64`;;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "p384_jscalarmul" subroutine_signatures)
    P384_JSCALARMUL_CORRECT
    P384_JSCALARMUL_EXEC;;

let P384_JSCALARMUL_SAFE = time prove
 (`exists f_events.
       forall e res scalar point pc stackpointer.
           ALL (nonoverlapping (stackpointer,7672))
           [word pc,21825; res,144; scalar,48; point,144] /\
           nonoverlapping (res,144) (word pc,21825)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) p384_jscalarmul_tmc /\
                    read RIP s = word (pc + 17) /\
                    read RSP s = word_add stackpointer (word 1072) /\
                    C_ARGUMENTS [res; scalar; point] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 711) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar point res pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,48; point,144; res,144; stackpointer,7672]
                         [res,144; stackpointer,7672]))
               (MAYCHANGE [RIP] ,,
                MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                MAYCHANGE
                [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                 ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
                MAYCHANGE
                [memory :> bytes (res,144);
                 memory :> bytes (stackpointer,7672)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMUL_DIGITS_SAFE "H_DG_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMUL_TABLE_SAFE "H_TB_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMUL_PLANES_SAFE "H_PL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMUL_SELECT_SAFE "H_SE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMUL_START_SAFE "H_ST_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMUL_WINDOWS_SAFE "H_WS_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMUL_END_SAFE "H_EN_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC
   `\(scalar:int64) (point:int64) (res:int64) (pc:num) (stackpointer:int64).
      f_ev_main scalar point res pc stackpointer:(uarch_event)list` THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_MAIN_SAFE_RUN_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* The subroutine safety, first with the precise SIMD frame that the Windows *)
(* wrapper needs; the IBT and Windows forms.                                 *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmul_noibt_safe_goal =
 `exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7720),7720))
        [word pc,LENGTH p384_jscalarmul_tmc; scalar,48; point,144] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH p384_jscalarmul_tmc;
         word_sub stackpointer (word 7720),7728]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p384_jscalarmul_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 7720))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,48; point,144; res,144;
                       word_sub stackpointer (word 7720),7728]
                      [res,144; word_sub stackpointer (word 7720),7720]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7720),7720)])`;;

let P384_JSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA = time prove
 (jsm_simd_frame 15 p384_jscalarmul_noibt_safe_goal,
  REWRITE_TAC[fst P384_JSCALARMUL_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_JSCALARMUL_EXEC
   (REWRITE_RULE[fst P384_JSCALARMUL_EXEC] P384_JSCALARMUL_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 7720 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_JSCALARMUL_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7720),7720))
        [word pc,LENGTH p384_jscalarmul_tmc; scalar,48; point,144] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH p384_jscalarmul_tmc;
         word_sub stackpointer (word 7720),7728]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p384_jscalarmul_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 7720))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,48; point,144; res,144;
                       word_sub stackpointer (word 7720),7728]
                      [res,144; word_sub stackpointer (word 7720),7720]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7720),7720)])`,
  JSM_FRAME_WEAKEN_SAFE_TAC P384_JSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA);;

let P384_JSCALARMUL_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7720),7720))
        [word pc,LENGTH p384_jscalarmul_mc; scalar,48; point,144] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH p384_jscalarmul_mc;
         word_sub stackpointer (word 7720),7728]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p384_jscalarmul_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 7720))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,48; point,144; res,144;
                       word_sub stackpointer (word 7720),7728]
                      [res,144; word_sub stackpointer (word 7720),7720]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7720),7720)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE P384_JSCALARMUL_NOIBT_SUBROUTINE_SAFE));;

(* Windows: as for correctness, the callee with the precise SIMD frame. *)

let JSM_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,th) frame (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[fst P384_JSCALARMUL_EXEC] th) "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[fst wexec] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  JSM_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `read RDX s`;
       pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`scalar:int64`; `point:int64`; `res:int64`;
                       `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  JSM_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let P384_JSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7912),7912))
        [word pc,LENGTH p384_jscalarmul_windows_tmc; scalar,48;
         point,144] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH p384_jscalarmul_windows_tmc;
         word_sub stackpointer (word 7912),7920]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p384_jscalarmul_windows_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 7912))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,48; point,144; res,144;
                       word_sub stackpointer (word 7912),7920]
                      [res,144; word_sub stackpointer (word 7912),7912]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7912),7912)])`,
  JSM_WINDOWS_SAFE_TAC
   (p384_jscalarmul_windows_tmc,WINDOWS_P384_JSCALARMUL_EXEC)
   (p384_jscalarmul_tmc,P384_JSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA)
   7912 (15,0x9f,18,32));;

let P384_JSCALARMUL_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 7912),7912))
        [word pc,LENGTH p384_jscalarmul_windows_mc; scalar,48;
         point,144] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH p384_jscalarmul_windows_mc;
         word_sub stackpointer (word 7912),7920]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p384_jscalarmul_windows_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 7912))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,48; point,144; res,144;
                       word_sub stackpointer (word 7912),7920]
                      [res,144; word_sub stackpointer (word 7912),7912]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7912),7912)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE P384_JSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
