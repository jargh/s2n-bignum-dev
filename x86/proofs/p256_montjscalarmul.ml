(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Montgomery-Jacobian scalar multiplication for NIST P-256 by signed odd    *)
(* 6-bit windows in tangent coordinates (x86, BMI2 + ADX for the field       *)
(* routines, AVX2 for the table lookups). The main code recodes the scalar   *)
(* and calls local routines: the 43 digit bytes (digits), the table of the   *)
(* 32 odd multiples at one common scale F (table: an interpreter of the      *)
(* table program, records of an operation number and frame offsets in       *)
(* read-only data, calling the field routines and conj), its byte planes     *)
(* (planes, calling transposeP), the 32 lookups of a batch of digits         *)
(* (select, calling selrows and transposeS), the start, the windows of a     *)
(* batch (windows, calling window: five tangent doublings dbltan, a doubling *)
(* dbl, optneg and the mixed addition madd) and the end. All field           *)
(* operations are calls of local routines: byte-identical copies of          *)
(* bignum_montmul_p256, bignum_montsqr_p256, bignum_add_p256,                *)
(* bignum_sub_p256, bignum_neg_p256, bignum_half_p256, bignum_triple_p256    *)
(* and bignum_optneg_p256, and fused Montgomery routines with one shared     *)
(* reduction (dot (a*b + c*d)/R, dotsq (a*b + c^2)/R, sqr2dot (a^2 + 2*b*c)/R, *)
(* sqrplus a^2/R + 2*s, negsqr -a^2/R) and lazyadd a + b. The routines'      *)
(* results are the let-chains of x86/proofs/utils/p256_jscalarmul_tangent.ml *)
(* in the Montgomery domain, whose mathematics gives the final theorem       *)
(* (JSM_MAIN_MATH).                                                          *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/p256_jscalarmul_tangent.ml";;
needs "x86/proofs/bignum_montmul_p256.ml";;
needs "x86/proofs/bignum_montsqr_p256.ml";;
needs "x86/proofs/bignum_add_p256.ml";;
needs "x86/proofs/bignum_sub_p256.ml";;
needs "x86/proofs/bignum_neg_p256.ml";;
needs "x86/proofs/bignum_half_p256.ml";;
needs "x86/proofs/bignum_triple_p256.ml";;
needs "x86/proofs/bignum_optneg_p256.ml";;

(* ------------------------------------------------------------------------- *)
(* Code. The bytes after the entry (ENDBR64 in the standard object, the      *)
(* Windows entry in the Windows one) are common to both objects; the one     *)
(* relocation is the RIP-relative address of the table program.             *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_relocs_from_elf "x86/p256/p256_montjscalarmul.o";;
 ****)

let p256_montjscalarmul_body : 'a. int list -> (int list -> 'a) ->
                               (string * int -> 'a) -> 'a list =
  fun prefix b ADDR -> [b(prefix @ [
  0x41; 0x57;              (* PUSH (% r15) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x81; 0xec; 0x48; 0x11; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 4424)) *)
  0x48; 0x89; 0x3c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rdi) *)
  0x48; 0x89; 0x54; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rdx) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x4c; 0x89; 0xc9;        (* MOV (% rcx) (% r9) *)
  0x4c; 0x89; 0xd2;        (* MOV (% rdx) (% r10) *)
  0x4c; 0x89; 0xdd;        (* MOV (% rbp) (% r11) *)
  0x49; 0xbe; 0x51; 0x25; 0x63; 0xfc; 0xc2; 0xca; 0xb9; 0xf3;
                           (* MOV (% r14) (Imm64 (word 17562291160714782033)) *)
  0x4c; 0x29; 0xf3;        (* SUB (% rbx) (% r14) *)
  0x49; 0xbe; 0x84; 0x9e; 0x17; 0xa7; 0xad; 0xfa; 0xe6; 0xbc;
                           (* MOV (% r14) (Imm64 (word 13611842547513532036)) *)
  0x4c; 0x19; 0xf1;        (* SBB (% rcx) (% r14) *)
  0x48; 0x83; 0xda; 0xff;  (* SBB (% rdx) (Imm8 (word 255)) *)
  0x49; 0xbe; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r14) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x19; 0xf5;        (* SBB (% rbp) (% r14) *)
  0x4c; 0x0f; 0x43; 0xc3;  (* CMOVAE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x43; 0xc9;  (* CMOVAE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x43; 0xd2;  (* CMOVAE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x43; 0xdd;  (* CMOVAE (% r11) (% rbp) *)
  0x48; 0xbb; 0x51; 0x25; 0x63; 0xfc; 0xc2; 0xca; 0xb9; 0xf3;
                           (* MOV (% rbx) (Imm64 (word 17562291160714782033)) *)
  0x48; 0xb9; 0x84; 0x9e; 0x17; 0xa7; 0xad; 0xfa; 0xe6; 0xbc;
                           (* MOV (% rcx) (Imm64 (word 13611842547513532036)) *)
  0x48; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967295)) *)
  0x48; 0xbd; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x29; 0xc3;        (* SUB (% rbx) (% r8) *)
  0x4c; 0x19; 0xc9;        (* SBB (% rcx) (% r9) *)
  0x4c; 0x19; 0xd2;        (* SBB (% rdx) (% r10) *)
  0x4c; 0x19; 0xdd;        (* SBB (% rbp) (% r11) *)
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
  0x49; 0x89; 0xde;        (* MOV (% r14) (% rbx) *)
  0x49; 0xc1; 0xee; 0x08;  (* SHR (% r14) (Imm8 (word 8)) *)
  0x49; 0x09; 0xce;        (* OR (% r14) (% rcx) *)
  0x49; 0x09; 0xd6;        (* OR (% r14) (% rdx) *)
  0x49; 0x09; 0xee;        (* OR (% r14) (% rbp) *)
  0x49; 0xbf; 0x51; 0x25; 0x63; 0xfc; 0xc2; 0xca; 0xb9; 0xf3;
                           (* MOV (% r15) (Imm64 (word 17562291160714782033)) *)
  0x49; 0x01; 0xdf;        (* ADD (% r15) (% rbx) *)
  0x49; 0x83; 0xfe; 0x01;  (* CMP (% r14) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0x42; 0xc7;  (* CMOVB (% r8) (% r15) *)
  0x49; 0xbf; 0x84; 0x9e; 0x17; 0xa7; 0xad; 0xfa; 0xe6; 0xbc;
                           (* MOV (% r15) (Imm64 (word 13611842547513532036)) *)
  0x4d; 0x0f; 0x42; 0xcf;  (* CMOVB (% r9) (% r15) *)
  0x49; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r15) (Imm32 (word 4294967295)) *)
  0x4d; 0x0f; 0x42; 0xd7;  (* CMOVB (% r10) (% r15) *)
  0x49; 0xbf; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r15) (Imm64 (word 18446744069414584320)) *)
  0x4d; 0x0f; 0x42; 0xdf;  (* CMOVB (% r11) (% r15) *)
  0x4d; 0x19; 0xff;        (* SBB (% r15) (% r15) *)
  0x4c; 0x31; 0x7c; 0x24; 0x10;
                           (* XOR (Memop Quadword (%% (rsp,16))) (% r15) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x49; 0xd1; 0xeb;        (* SHR (% r11) (Imm8 (word 1)) *)
  0x4c; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r11) *)
  0x48; 0xc7; 0x44; 0x24; 0x38; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,56))) (Imm32 (word 2)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x18;
                           (* LEA (% rsi) (%% (rsp,24)) *)
  0xe8; 0x0d; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 269)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8b; 0x74; 0x24; 0x08;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x8d; 0x15]); ADDR ("WHOLE_READONLY_data",(-4)); b[
                           (* LEA (% rdx) (Riprel (word_sx (iword (&WHOLE_READONLY_data - (&pc + &386))))) *)
  0xe8; 0x79; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 377)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2368)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,320)) *)
  0xe8; 0xe4; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1508)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,320)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2368)) *)
  0x48; 0x8d; 0x54; 0x24; 0x4b;
                           (* LEA (% rdx) (%% (rsp,75)) *)
  0xe8; 0x8a; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2954)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2304)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0xe8; 0x6d; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5229)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,320)) *)
  0x48; 0x8d; 0x54; 0x24; 0x4b;
                           (* LEA (% rdx) (%% (rsp,75)) *)
  0xb9; 0x1f; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 31)) *)
  0xe8; 0x4e; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5454)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,320)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2368)) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0xe8; 0x34; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2868)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,320)) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0xb9; 0x0b; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 11)) *)
  0xe8; 0x15; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5397)) *)
  0x48; 0x8b; 0x3c; 0x24;  (* MOV (% rdi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0x48; 0x8b; 0x4c; 0x24; 0x10;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,16))) *)
  0xe8; 0xf7; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6391)) *)
  0x48; 0x81; 0xc4; 0x48; 0x11; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 4424)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x40; 0x00;  (* NOP_N (Memop Doubleword (%% (rax,0))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x5e; 0x20;  (* MOV (% rbx) (Memop Quadword (%% (rsi,32))) *)
  0x41; 0xbc; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r12d) (Imm32 (word 128)) *)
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
  0x44; 0x31; 0xe1;        (* XOR (% ecx) (% r12d) *)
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
  0x48; 0xc1; 0xeb; 0x06;  (* SHR (% rbx) (Imm8 (word 6)) *)
  0x41; 0x81; 0xf4; 0x80; 0x00; 0x00; 0x00;
                           (* XOR (% r12d) (Imm32 (word 128)) *)
  0x48; 0x83; 0xc6; 0x01;  (* ADD (% rsi) (Imm8 (word 1)) *)
  0x48; 0x83; 0xfe; 0x2b;  (* CMP (% rsi) (Imm8 (word 43)) *)
  0x75; 0xb1;              (* JNE (Imm8 (word 177)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x40; 0x00;  (* NOP_N (Memop Doubleword (%% (rax,0))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x89; 0xfd;        (* MOV (% rbp) (% rdi) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x89; 0x85; 0x40; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2368))) (% rax) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x85; 0x48; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2376))) (% rax) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x85; 0x50; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2384))) (% rax) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x89; 0x85; 0x58; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2392))) (% rax) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x89; 0x85; 0x60; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2400))) (% rax) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x89; 0x85; 0x68; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2408))) (% rax) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x89; 0x85; 0x70; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2416))) (% rax) *)
  0x48; 0x8b; 0x46; 0x38;  (* MOV (% rax) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x89; 0x85; 0x78; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2424))) (% rax) *)
  0x48; 0x8b; 0x46; 0x40;  (* MOV (% rax) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x89; 0x85; 0x80; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2432))) (% rax) *)
  0x48; 0x8b; 0x46; 0x48;  (* MOV (% rax) (Memop Quadword (%% (rsi,72))) *)
  0x48; 0x89; 0x85; 0x88; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2440))) (% rax) *)
  0x48; 0x8b; 0x46; 0x50;  (* MOV (% rax) (Memop Quadword (%% (rsi,80))) *)
  0x48; 0x89; 0x85; 0x90; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2448))) (% rax) *)
  0x48; 0x8b; 0x46; 0x58;  (* MOV (% rax) (Memop Quadword (%% (rsi,88))) *)
  0x48; 0x89; 0x85; 0x98; 0x09; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbp,2456))) (% rax) *)
  0x41; 0xbc; 0xbc; 0x00; 0x00; 0x00;
                           (* MOV (% r12d) (Imm32 (word 188)) *)
  0x0f; 0xb7; 0x03;        (* MOVZX (% eax) (Memop Word (%% (rbx,0))) *)
  0x85; 0xc0;              (* TEST (% eax) (% eax) *)
  0x74; 0x6a;              (* JE (Imm8 (word 106)) *)
  0x83; 0xf8; 0x01;        (* CMP (% eax) (Imm8 (word 1)) *)
  0x0f; 0x84; 0x8e; 0x00; 0x00; 0x00;
                           (* JE (Imm32 (word 142)) *)
  0x83; 0xf8; 0x02;        (* CMP (% eax) (Imm8 (word 2)) *)
  0x0f; 0x84; 0xb2; 0x00; 0x00; 0x00;
                           (* JE (Imm32 (word 178)) *)
  0x83; 0xf8; 0x03;        (* CMP (% eax) (Imm8 (word 3)) *)
  0x0f; 0x84; 0xcf; 0x00; 0x00; 0x00;
                           (* JE (Imm32 (word 207)) *)
  0x83; 0xf8; 0x04;        (* CMP (% eax) (Imm8 (word 4)) *)
  0x0f; 0x84; 0x1a; 0x01; 0x00; 0x00;
                           (* JE (Imm32 (word 282)) *)
  0x83; 0xf8; 0x05;        (* CMP (% eax) (Imm8 (word 5)) *)
  0x0f; 0x84; 0x3e; 0x01; 0x00; 0x00;
                           (* JE (Imm32 (word 318)) *)
  0x83; 0xf8; 0x06;        (* CMP (% eax) (Imm8 (word 6)) *)
  0x0f; 0x84; 0x69; 0x01; 0x00; 0x00;
                           (* JE (Imm32 (word 361)) *)
  0x83; 0xf8; 0x07;        (* CMP (% eax) (Imm8 (word 7)) *)
  0x0f; 0x84; 0x83; 0x01; 0x00; 0x00;
                           (* JE (Imm32 (word 387)) *)
  0x83; 0xf8; 0x08;        (* CMP (% eax) (Imm8 (word 8)) *)
  0x0f; 0x84; 0xab; 0x01; 0x00; 0x00;
                           (* JE (Imm32 (word 427)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x48; 0x83; 0xc3; 0x06;  (* ADD (% rbx) (Imm8 (word 6)) *)
  0xe8; 0x87; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7815)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x75; 0x94;              (* JNE (Imm8 (word 148)) *)
  0xe9; 0xc0; 0x01; 0x00; 0x00;
                           (* JMP (Imm32 (word 448)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x0f; 0xb7; 0x53; 0x06;  (* MOVZX (% edx) (Memop Word (%% (rbx,6))) *)
  0x48; 0x01; 0xea;        (* ADD (% rdx) (% rbp) *)
  0x48; 0x83; 0xc3; 0x08;  (* ADD (% rbx) (Imm8 (word 8)) *)
  0xe8; 0x9e; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6046)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x67; 0xff; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294967143)) *)
  0xe9; 0x93; 0x01; 0x00; 0x00;
                           (* JMP (Imm32 (word 403)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x0f; 0xb7; 0x53; 0x06;  (* MOVZX (% edx) (Memop Word (%% (rbx,6))) *)
  0x48; 0x01; 0xea;        (* ADD (% rdx) (% rbp) *)
  0x48; 0x83; 0xc3; 0x08;  (* ADD (% rbx) (Imm8 (word 8)) *)
  0xe8; 0xb1; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7345)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x3a; 0xff; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294967098)) *)
  0xe9; 0x66; 0x01; 0x00; 0x00;
                           (* JMP (Imm32 (word 358)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x48; 0x83; 0xc3; 0x06;  (* ADD (% rbx) (Imm8 (word 6)) *)
  0xe8; 0xcb; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6603)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x14; 0xff; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294967060)) *)
  0xe9; 0x40; 0x01; 0x00; 0x00;
                           (* JMP (Imm32 (word 320)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x0f; 0xb7; 0x53; 0x06;  (* MOVZX (% edx) (Memop Word (%% (rbx,6))) *)
  0x48; 0x01; 0xea;        (* ADD (% rdx) (% rbp) *)
  0x0f; 0xb7; 0x4b; 0x08;  (* MOVZX (% ecx) (Memop Word (%% (rbx,8))) *)
  0x48; 0x01; 0xe9;        (* ADD (% rcx) (% rbp) *)
  0x44; 0x0f; 0xb7; 0x43; 0x0a;
                           (* MOVZX (% r8d) (Memop Word (%% (rbx,10))) *)
  0x49; 0x01; 0xe8;        (* ADD (% r8) (% rbp) *)
  0x44; 0x0f; 0xb7; 0x4b; 0x0c;
                           (* MOVZX (% r9d) (Memop Word (%% (rbx,12))) *)
  0x49; 0x01; 0xe9;        (* ADD (% r9) (% rbp) *)
  0x44; 0x0f; 0xb7; 0x53; 0x0e;
                           (* MOVZX (% r10d) (Memop Word (%% (rbx,14))) *)
  0x49; 0x01; 0xea;        (* ADD (% r10) (% rbp) *)
  0x44; 0x0f; 0xb7; 0x5b; 0x10;
                           (* MOVZX (% r11d) (Memop Word (%% (rbx,16))) *)
  0x49; 0x01; 0xeb;        (* ADD (% r11) (% rbp) *)
  0x48; 0x83; 0xc3; 0x12;  (* ADD (% rbx) (Imm8 (word 18)) *)
  0xe8; 0x37; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 311)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0xc0; 0xfe; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966976)) *)
  0xe9; 0xec; 0x00; 0x00; 0x00;
                           (* JMP (Imm32 (word 236)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x0f; 0xb7; 0x53; 0x06;  (* MOVZX (% edx) (Memop Word (%% (rbx,6))) *)
  0x48; 0x01; 0xea;        (* ADD (% rdx) (% rbp) *)
  0x48; 0x83; 0xc3; 0x08;  (* ADD (% rbx) (Imm8 (word 8)) *)
  0xe8; 0x8a; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7050)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x93; 0xfe; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966931)) *)
  0xe9; 0xbf; 0x00; 0x00; 0x00;
                           (* JMP (Imm32 (word 191)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x0f; 0xb7; 0x53; 0x06;  (* MOVZX (% edx) (Memop Word (%% (rbx,6))) *)
  0x48; 0x01; 0xea;        (* ADD (% rdx) (% rbp) *)
  0x0f; 0xb7; 0x4b; 0x08;  (* MOVZX (% ecx) (Memop Word (%% (rbx,8))) *)
  0x48; 0x01; 0xe9;        (* ADD (% rcx) (% rbp) *)
  0x48; 0x83; 0xc3; 0x0a;  (* ADD (% rbx) (Imm8 (word 10)) *)
  0xe8; 0xd6; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8918)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x5f; 0xfe; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966879)) *)
  0xe9; 0x8b; 0x00; 0x00; 0x00;
                           (* JMP (Imm32 (word 139)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x48; 0x83; 0xc3; 0x06;  (* ADD (% rbx) (Imm8 (word 6)) *)
  0xe8; 0x30; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7216)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x39; 0xfe; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966841)) *)
  0xeb; 0x68;              (* JMP (Imm8 (word 104)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x0f; 0xb7; 0x53; 0x06;  (* MOVZX (% edx) (Memop Word (%% (rbx,6))) *)
  0x48; 0x01; 0xea;        (* ADD (% rdx) (% rbp) *)
  0x0f; 0xb7; 0x4b; 0x08;  (* MOVZX (% ecx) (Memop Word (%% (rbx,8))) *)
  0x48; 0x01; 0xe9;        (* ADD (% rcx) (% rbp) *)
  0x48; 0x83; 0xc3; 0x0a;  (* ADD (% rbx) (Imm8 (word 10)) *)
  0xe8; 0x7f; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9855)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x08; 0xfe; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966792)) *)
  0xeb; 0x37;              (* JMP (Imm8 (word 55)) *)
  0x0f; 0xb7; 0x7b; 0x02;  (* MOVZX (% edi) (Memop Word (%% (rbx,2))) *)
  0x48; 0x01; 0xef;        (* ADD (% rdi) (% rbp) *)
  0x0f; 0xb7; 0x73; 0x04;  (* MOVZX (% esi) (Memop Word (%% (rbx,4))) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x0f; 0xb7; 0x53; 0x06;  (* MOVZX (% edx) (Memop Word (%% (rbx,6))) *)
  0x48; 0x01; 0xea;        (* ADD (% rdx) (% rbp) *)
  0x0f; 0xb7; 0x4b; 0x08;  (* MOVZX (% ecx) (Memop Word (%% (rbx,8))) *)
  0x48; 0x01; 0xe9;        (* ADD (% rcx) (% rbp) *)
  0x44; 0x0f; 0xb7; 0x43; 0x0a;
                           (* MOVZX (% r8d) (Memop Word (%% (rbx,10))) *)
  0x49; 0x01; 0xe8;        (* ADD (% r8) (% rbp) *)
  0x48; 0x83; 0xc3; 0x0c;  (* ADD (% rbx) (Imm8 (word 12)) *)
  0xe8; 0x06; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7686)) *)
  0x41; 0x83; 0xec; 0x01;  (* SUB (% r12d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0xcf; 0xfd; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966735)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0x98; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 152)) *)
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
  0xe8; 0x43; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6723)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (r13,0)) *)
  0xe8; 0xb1; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6833)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x50;
                           (* LEA (% rdi) (%% (rsp,80)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x49; 0x8d; 0x16;        (* LEA (% rdx) (%% (r14,0)) *)
  0xe8; 0x5f; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5471)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x74; 0x24; 0x50;
                           (* LEA (% rsi) (%% (rsp,80)) *)
  0xe8; 0xd0; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6096)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x54; 0x24; 0x10;
                           (* LEA (% rdx) (%% (rsp,16)) *)
  0xe8; 0x7e; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6782)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8b; 0x34; 0x24;  (* MOV (% rsi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8d; 0x13;        (* LEA (% rdx) (%% (rbx,0)) *)
  0xe8; 0x6d; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6765)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x70;
                           (* LEA (% rdi) (%% (rsp,112)) *)
  0x48; 0x8d; 0x74; 0x24; 0x50;
                           (* LEA (% rsi) (%% (rsp,80)) *)
  0x48; 0x8d; 0x54; 0x24; 0x50;
                           (* LEA (% rdx) (%% (rsp,80)) *)
  0xe8; 0xd9; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6617)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x50;
                           (* LEA (% rdi) (%% (rsp,80)) *)
  0x48; 0x8d; 0x74; 0x24; 0x70;
                           (* LEA (% rsi) (%% (rsp,112)) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0xe8; 0x05; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5381)) *)
  0x48; 0x8d; 0x7b; 0x20;  (* LEA (% rdi) (%% (rbx,32)) *)
  0x48; 0x8d; 0x74; 0x24; 0x50;
                           (* LEA (% rsi) (%% (rsp,80)) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0xe8; 0x32; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6706)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (r13,0)) *)
  0xe8; 0xa0; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6560)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x50;
                           (* LEA (% rdi) (%% (rsp,80)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x49; 0x8d; 0x16;        (* LEA (% rdx) (%% (r14,0)) *)
  0xe8; 0xce; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5326)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x74; 0x24; 0x50;
                           (* LEA (% rsi) (%% (rsp,80)) *)
  0xe8; 0x3f; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 5951)) *)
  0x48; 0x8d; 0x7d; 0x00;  (* LEA (% rdi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x54; 0x24; 0x10;
                           (* LEA (% rdx) (%% (rsp,16)) *)
  0xe8; 0xec; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6636)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x10;
                           (* LEA (% rdi) (%% (rsp,16)) *)
  0x48; 0x8b; 0x34; 0x24;  (* MOV (% rsi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (rbp,0)) *)
  0xe8; 0xda; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6618)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x74; 0x24; 0x50;
                           (* LEA (% rsi) (%% (rsp,80)) *)
  0x48; 0x8d; 0x54; 0x24; 0x50;
                           (* LEA (% rdx) (%% (rsp,80)) *)
  0xe8; 0x46; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6470)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x50;
                           (* LEA (% rdi) (%% (rsp,80)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x54; 0x24; 0x10;
                           (* LEA (% rdx) (%% (rsp,16)) *)
  0xe8; 0x72; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5234)) *)
  0x48; 0x8d; 0x7d; 0x20;  (* LEA (% rdi) (%% (rbp,32)) *)
  0x48; 0x8d; 0x74; 0x24; 0x50;
                           (* LEA (% rsi) (%% (rsp,80)) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0xe8; 0x1f; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6431)) *)
  0x48; 0x81; 0xc4; 0x98; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 152)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x90;              (* NOP *)
  0x48; 0x83; 0xec; 0x08;  (* SUB (% rsp) (Imm8 (word 8)) *)
  0xe8; 0x77; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 119)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0x81; 0xc7; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rdi) (Imm32 (word 512)) *)
  0xe8; 0x67; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 103)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0x81; 0xc7; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rdi) (Imm32 (word 512)) *)
  0xe8; 0x57; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 87)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0x81; 0xc7; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rdi) (Imm32 (word 512)) *)
  0xe8; 0x47; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 71)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x48; 0x83; 0xc4; 0x08;  (* ADD (% rsp) (Imm8 (word 8)) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%%% (rax,0,rax))) *)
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
  0xc4; 0xe3; 0x7d; 0x38; 0x86; 0x00; 0x04; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (Memop Word128 (%% (rsi,1024)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x40;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,64))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x40; 0x04; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,1088)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,128))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0x80; 0x04; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,1152)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,192))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0xc0; 0x04; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,1216)))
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
  0xc5; 0xfa; 0x6f; 0x86; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,256))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0x86; 0x00; 0x05; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (Memop Word128 (%% (rsi,1280)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,320))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x40; 0x05; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,1344)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,384))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0x80; 0x05; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,1408)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,448))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0xc0; 0x05; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,1472)))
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
  0xc5; 0xfa; 0x6f; 0x86; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,512))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0x86; 0x00; 0x06; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (Memop Word128 (%% (rsi,1536)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,576))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x40; 0x06; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,1600)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,640))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0x80; 0x06; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,1664)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0xc0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,704))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0xc0; 0x06; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,1728)))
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
  0xc5; 0xfa; 0x6f; 0x86; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,768))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0x86; 0x00; 0x07; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (Memop Word128 (%% (rsi,1792)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x40; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,832))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x40; 0x07; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,1856)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0x80; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,896))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0x80; 0x07; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,1920)))
(Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,960))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0xc0; 0x07; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,1984)))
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
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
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
  0xe8; 0x7d; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 125)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0xe8; 0x32; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 818)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0xb5; 0x00; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,512)) *)
  0xe8; 0x63; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 99)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x7b; 0x10;  (* LEA (% rdi) (%% (rbx,16)) *)
  0xe8; 0x17; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 791)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0xb5; 0x00; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1024)) *)
  0xe8; 0x48; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 72)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x7b; 0x20;  (* LEA (% rdi) (%% (rbx,32)) *)
  0xe8; 0xfc; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 764)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x8d; 0xb5; 0x00; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1536)) *)
  0xe8; 0x2d; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 45)) *)
  0x48; 0x89; 0xe6;        (* MOV (% rsi) (% rsp) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0xe8; 0xe1; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 737)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x48; 0x81; 0xc4; 0x08; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 520)) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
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
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x90;              (* NOP *)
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
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x00; 0x04; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1024))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x4f; 0x40;
                           (* VMOVDQU (Memop Word128 (%% (rdi,64))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x40; 0x04; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1088))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,128))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x80; 0x04; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1152))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,192))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xc0; 0x04; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1216))) (%_% ymm3) (Imm8 (word 1)) *)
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
  0xc5; 0xfa; 0x7f; 0x87; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,256))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x00; 0x05; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1280))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,320))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x40; 0x05; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1344))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,384))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x80; 0x05; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1408))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,448))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xc0; 0x05; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1472))) (%_% ymm3) (Imm8 (word 1)) *)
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
  0xc5; 0xfa; 0x7f; 0x87; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,512))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x00; 0x06; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1536))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,576))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x40; 0x06; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1600))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,640))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x80; 0x06; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1664))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xc0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,704))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xc0; 0x06; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1728))) (%_% ymm3) (Imm8 (word 1)) *)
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
  0xc5; 0xfa; 0x7f; 0x87; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,768))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x00; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1792))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x40; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,832))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x40; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1856))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x80; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,896))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x80; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1920))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,960))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xc0; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1984))) (%_% ymm3) (Imm8 (word 1)) *)
  0x48; 0x81; 0xc4; 0x08; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 520)) *)
  0xc3;                    (* RET *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x81; 0xec; 0x80; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 128)) *)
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
  0x48; 0xc7; 0x43; 0x40; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rbx,64))) (Imm32 (word 1)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x89; 0x43; 0x48;  (* MOV (Memop Quadword (%% (rbx,72))) (% rax) *)
  0x48; 0xc7; 0x43; 0x50; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (Memop Quadword (%% (rbx,80))) (Imm32 (word 4294967295)) *)
  0x48; 0xb8; 0xfe; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967294)) *)
  0x48; 0x89; 0x43; 0x58;  (* MOV (Memop Quadword (%% (rbx,88))) (% rax) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0xe8; 0x74; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1908)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x23; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2595)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x92; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2450)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0xe8; 0xbf; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1215)) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x72; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2930)) *)
  0x48; 0x8d; 0xbb; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,128)) *)
  0x48; 0x8d; 0x73; 0x20;  (* LEA (% rsi) (%% (rbx,32)) *)
  0xe8; 0xe2; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7138)) *)
  0x48; 0x81; 0xc4; 0x80; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 128)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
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
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x4c; 0x89; 0xee;        (* MOV (% rsi) (% r13) *)
  0x48; 0xc1; 0xe6; 0x06;  (* SHL (% rsi) (Imm8 (word 6)) *)
  0x48; 0x01; 0xee;        (* ADD (% rsi) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x46; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 70)) *)
  0x4d; 0x85; 0xed;        (* TEST (% r13) (% r13) *)
  0x75; 0xd7;              (* JNE (Imm8 (word 215)) *)
  0x48; 0x83; 0xc4; 0x08;  (* ADD (% rsp) (Imm8 (word 8)) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x83; 0xec; 0x20;  (* SUB (% rsp) (Imm8 (word 32)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x67; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 103)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x5f; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 95)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x57; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 87)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x4f; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 79)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x47; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 71)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0xff; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 255)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x4c; 0x89; 0xe6;        (* MOV (% rsi) (% r12) *)
  0x48; 0x8d; 0x55; 0x20;  (* LEA (% rdx) (%% (rbp,32)) *)
  0xe8; 0x2f; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2863)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x89; 0xee;        (* MOV (% rsi) (% rbp) *)
  0x48; 0x89; 0xe2;        (* MOV (% rdx) (% rsp) *)
  0xe8; 0x61; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 353)) *)
  0x48; 0x83; 0xc4; 0x20;  (* ADD (% rsp) (Imm8 (word 32)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x90;              (* NOP *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x83; 0xec; 0x40;  (* SUB (% rsp) (Imm8 (word 64)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x93; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,128)) *)
  0xe8; 0x65; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 869)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0xd5; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6101)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x04; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7428)) *)
  0x48; 0x8d; 0x7b; 0x40;  (* LEA (% rdi) (%% (rbx,64)) *)
  0x48; 0x8d; 0x73; 0x40;  (* LEA (% rsi) (%% (rbx,64)) *)
  0x48; 0x8d; 0x53; 0x20;  (* LEA (% rdx) (%% (rbx,32)) *)
  0xe8; 0x33; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 819)) *)
  0x48; 0x8d; 0x7b; 0x20;  (* LEA (% rdi) (%% (rbx,32)) *)
  0x48; 0x8d; 0xb3; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,128)) *)
  0x48; 0x8d; 0x53; 0x60;  (* LEA (% rdx) (%% (rbx,96)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x20;
                           (* LEA (% rcx) (%% (rsp,32)) *)
  0xe8; 0x5a; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 4954)) *)
  0x48; 0x8d; 0xbb; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,128)) *)
  0x48; 0x8d; 0x73; 0x20;  (* LEA (% rsi) (%% (rbx,32)) *)
  0xe8; 0x4a; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6730)) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x53; 0x20;  (* LEA (% rdx) (%% (rbx,32)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x20;
                           (* LEA (% rcx) (%% (rsp,32)) *)
  0xe8; 0x34; 0x0f; 0x00; 0x00;
                           (* CALL (Imm32 (word 3892)) *)
  0x48; 0x83; 0xc4; 0x40;  (* ADD (% rsp) (Imm8 (word 64)) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x90;              (* NOP *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x83; 0xec; 0x40;  (* SUB (% rsp) (Imm8 (word 64)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x93; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,128)) *)
  0xe8; 0xa5; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 677)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x15; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 5909)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x44; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7236)) *)
  0x48; 0x8d; 0x7b; 0x40;  (* LEA (% rdi) (%% (rbx,64)) *)
  0x48; 0x8d; 0x73; 0x40;  (* LEA (% rsi) (%% (rbx,64)) *)
  0x48; 0x8d; 0x53; 0x20;  (* LEA (% rdx) (%% (rbx,32)) *)
  0xe8; 0x73; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 627)) *)
  0x48; 0x8d; 0x7b; 0x20;  (* LEA (% rdi) (%% (rbx,32)) *)
  0x48; 0x8d; 0xb3; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,128)) *)
  0x48; 0x8d; 0x53; 0x60;  (* LEA (% rdx) (%% (rbx,96)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x20;
                           (* LEA (% rcx) (%% (rsp,32)) *)
  0xe8; 0x9a; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4762)) *)
  0x48; 0x83; 0xc4; 0x40;  (* ADD (% rsp) (Imm8 (word 64)) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x81; 0xec; 0xe0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 224)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x73; 0x40;  (* LEA (% rsi) (%% (rbx,64)) *)
  0xe8; 0x9f; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1183)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x0d; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 525)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x13;        (* LEA (% rdx) (%% (rbx,0)) *)
  0xe8; 0x3b; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1851)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x73; 0x40;  (* LEA (% rsi) (%% (rbx,64)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0xe9; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 489)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0xe8; 0x5b; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1115)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x20;
                           (* LEA (% rdx) (%% (rsp,32)) *)
  0xe8; 0xc8; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 456)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x53; 0x20;  (* LEA (% rdx) (%% (rbx,32)) *)
  0xe8; 0xf5; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1781)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0xe8; 0xe6; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 2022)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x92; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 402)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x7c; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 380)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xee; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 1006)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0xe8; 0x95; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1685)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0xe8; 0x7c; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1660)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,160)) *)
  0xe8; 0x68; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1640)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0xe8; 0x54; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1620)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,160)) *)
  0xe8; 0x3b; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1595)) *)
  0x48; 0x8d; 0x7b; 0x40;  (* LEA (% rdi) (%% (rbx,64)) *)
  0x48; 0x8d; 0x73; 0x40;  (* LEA (% rsi) (%% (rbx,64)) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0xe8; 0xe9; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 233)) *)
  0x48; 0x8d; 0x7b; 0x20;  (* LEA (% rdi) (%% (rbx,32)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0x48; 0x8d; 0x4b; 0x20;  (* LEA (% rcx) (%% (rbx,32)) *)
  0x4c; 0x8d; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% r8) (%% (rsp,160)) *)
  0xe8; 0xcb; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2251)) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x60;
                           (* LEA (% rcx) (%% (rsp,96)) *)
  0x4c; 0x8d; 0x43; 0x20;  (* LEA (% r8) (%% (rbx,32)) *)
  0xe8; 0xad; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2221)) *)
  0x48; 0x8d; 0xbb; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,128)) *)
  0x48; 0x8d; 0x73; 0x20;  (* LEA (% rsi) (%% (rbx,32)) *)
  0xe8; 0xdd; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6109)) *)
  0x48; 0x81; 0xc4; 0xe0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 224)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x0f; 0x1f; 0x44; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x48; 0x83; 0xec; 0x28;  (* SUB (% rsp) (Imm8 (word 40)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x49; 0x89; 0xcd;        (* MOV (% r13) (% rcx) *)
  0x48; 0x8d; 0x7b; 0x40;  (* LEA (% rdi) (%% (rbx,64)) *)
  0x48; 0x8d; 0x75; 0x40;  (* LEA (% rsi) (%% (rbp,64)) *)
  0x49; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (r12,0)) *)
  0xe8; 0x59; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 89)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x75; 0x20;  (* LEA (% rsi) (%% (rbp,32)) *)
  0xe8; 0x8c; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1676)) *)
  0x48; 0x8d; 0x7b; 0x20;  (* LEA (% rdi) (%% (rbx,32)) *)
  0x4c; 0x89; 0xee;        (* MOV (% rsi) (% r13) *)
  0x48; 0x89; 0xe2;        (* MOV (% rdx) (% rsp) *)
  0xe8; 0xbd; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1981)) *)
  0x48; 0x8b; 0x45; 0x00;  (* MOV (% rax) (Memop Quadword (%% (rbp,0))) *)
  0x48; 0x89; 0x03;        (* MOV (Memop Quadword (%% (rbx,0))) (% rax) *)
  0x48; 0x8b; 0x45; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rbp,8))) *)
  0x48; 0x89; 0x43; 0x08;  (* MOV (Memop Quadword (%% (rbx,8))) (% rax) *)
  0x48; 0x8b; 0x45; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rbp,16))) *)
  0x48; 0x89; 0x43; 0x10;  (* MOV (Memop Quadword (%% (rbx,16))) (% rax) *)
  0x48; 0x8b; 0x45; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rbp,24))) *)
  0x48; 0x89; 0x43; 0x18;  (* MOV (Memop Quadword (%% (rbx,24))) (% rax) *)
  0x48; 0x83; 0xc4; 0x28;  (* ADD (% rsp) (Imm8 (word 40)) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x4d; 0x11; 0xec;        (* ADC (% r12) (% r13) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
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
  0x4d; 0x11; 0xf5;        (* ADC (% r13) (% r14) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0xf7; 0xd2;        (* NOT (% rdx) *)
  0x48; 0x8d; 0x52; 0x02;  (* LEA (% rdx) (%% (rdx,2)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xef;
                           (* ADCX (% r13) (% r15) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xf7;
                           (* ADOX (% r14) (% r15) *)
  0x4d; 0x11; 0xfe;        (* ADC (% r14) (% r15) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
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
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% r8) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0x49; 0x11; 0xde;        (* ADC (% r14) (% rbx) *)
  0x4d; 0x11; 0xc7;        (* ADC (% r15) (% r8) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xc6;        (* ADC (% r14) (% rax) *)
  0x49; 0x11; 0xdf;        (* ADC (% r15) (% rbx) *)
  0x4d; 0x11; 0xc8;        (* ADC (% r8) (% r9) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0xf7; 0xd2;        (* NOT (% rdx) *)
  0x48; 0x8d; 0x52; 0x02;  (* LEA (% rdx) (%% (rdx,2)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADCX (% r15) (% r9) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% r9) *)
  0x4d; 0x11; 0xc8;        (* ADC (% r8) (% r9) *)
  0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 1)) *)
  0x4c; 0x01; 0xe1;        (* ADD (% rcx) (% r12) *)
  0x48; 0xff; 0xca;        (* DEC (% rdx) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x49; 0xff; 0xc9;        (* DEC (% r9) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x4d; 0x11; 0xf1;        (* ADC (% r9) (% r14) *)
  0x41; 0xbb; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r11d) (Imm32 (word 4294967294)) *)
  0x4d; 0x11; 0xfb;        (* ADC (% r11) (% r15) *)
  0x4c; 0x11; 0xc0;        (* ADC (% rax) (% r8) *)
  0x4c; 0x0f; 0x42; 0xe1;  (* CMOVB (% r12) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xea;  (* CMOVB (% r13) (% rdx) *)
  0x4d; 0x0f; 0x42; 0xf1;  (* CMOVB (% r14) (% r9) *)
  0x4d; 0x0f; 0x42; 0xfb;  (* CMOVB (% r15) (% r11) *)
  0x4c; 0x89; 0x27;        (* MOV (Memop Quadword (%% (rdi,0))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r13) *)
  0x4c; 0x89; 0x77; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r15) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x80; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%% (rax,0))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0xfa;
                           (* MULX4 (% r15,% r8) (% rdx,% rdx) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x76; 0x18;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x49; 0x11; 0xee;        (* ADC (% r14) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xcf;
                           (* ADOX (% r9) (% r15) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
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
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xea;
                           (* ADOX (% r13) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xfa;
                           (* MULX4 (% r15,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% r15) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0x41; 0x89; 0xe9;        (* MOV (% r9d) (% ebp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADCX (% r9) (% rbp) *)
  0x4d; 0x01; 0xce;        (* ADD (% r14) (% r9) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0x41; 0x89; 0xe8;        (* MOV (% r8d) (% ebp) *)
  0x49; 0x11; 0xe8;        (* ADC (% r8) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADOX (% r8) (% rbp) *)
  0x49; 0x11; 0xe8;        (* ADC (% r8) (% rbp) *)
  0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 1)) *)
  0x4c; 0x01; 0xe1;        (* ADD (% rcx) (% r12) *)
  0x48; 0x8d; 0x52; 0xff;  (* LEA (% rdx) (%% (rdx,18446744073709551615)) *)
  0x4c; 0x11; 0xea;        (* ADC (% rdx) (% r13) *)
  0x48; 0x8d; 0x6d; 0xff;  (* LEA (% rbp) (%% (rbp,18446744073709551615)) *)
  0x48; 0x89; 0xe8;        (* MOV (% rax) (% rbp) *)
  0x4c; 0x11; 0xf5;        (* ADC (% rbp) (% r14) *)
  0x41; 0xbb; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r11d) (Imm32 (word 4294967294)) *)
  0x4d; 0x11; 0xfb;        (* ADC (% r11) (% r15) *)
  0x4c; 0x11; 0xc0;        (* ADC (% rax) (% r8) *)
  0x4c; 0x0f; 0x42; 0xe1;  (* CMOVB (% r12) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xea;  (* CMOVB (% r13) (% rdx) *)
  0x4c; 0x0f; 0x42; 0xf5;  (* CMOVB (% r14) (% rbp) *)
  0x4d; 0x0f; 0x42; 0xfb;  (* CMOVB (% r15) (% r11) *)
  0x4c; 0x89; 0x27;        (* MOV (Memop Quadword (%% (rdi,0))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r13) *)
  0x4c; 0x89; 0x77; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r15) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x4d; 0x31; 0xdb;        (* XOR (% r11) (% r11) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x03; 0x02;        (* ADD (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x13; 0x4a; 0x08;  (* ADC (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x13; 0x42; 0x10;  (* ADC (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x13; 0x4a; 0x18;  (* ADC (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x48; 0x83; 0xe8; 0xff;  (* SUB (% rax) (Imm8 (word 255)) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xd1;        (* SBB (% rcx) (% r10) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0x49; 0x19; 0xd1;        (* SBB (% r9) (% rdx) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x21; 0xda;        (* AND (% rdx) (% r11) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x90;                    (* NOP *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x2b; 0x02;        (* SUB (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x1b; 0x4a; 0x08;  (* SBB (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x1b; 0x42; 0x10;  (* SBB (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x1b; 0x4a; 0x18;  (* SBB (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x80; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%% (rax,0))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x49; 0x89; 0xc2;        (* MOV (% r10) (% rax) *)
  0x49; 0x09; 0xca;        (* OR (% r10) (% rcx) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4d; 0x89; 0xc3;        (* MOV (% r11) (% r8) *)
  0x4d; 0x09; 0xcb;        (* OR (% r11) (% r9) *)
  0x4d; 0x09; 0xd3;        (* OR (% r11) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x49; 0xbb; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm64 (word 18446744069414584321)) *)
  0x49; 0x21; 0xd2;        (* AND (% r10) (% rdx) *)
  0x49; 0x21; 0xd3;        (* AND (% r11) (% rdx) *)
  0x48; 0x29; 0xc2;        (* SUB (% rdx) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x19; 0xc0;        (* SBB (% rax) (% r8) *)
  0x4d; 0x19; 0xcb;        (* SBB (% r11) (% r9) *)
  0x48; 0x89; 0x17;        (* MOV (Memop Quadword (%% (rdi,0))) (% rdx) *)
  0x4c; 0x89; 0x57; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r10) *)
  0x48; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rax) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x40; 0x00;  (* NOP_N (Memop Doubleword (%% (rax,0))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 1)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x4d; 0x31; 0xc9;        (* XOR (% r9) (% r9) *)
  0x48; 0x21; 0xca;        (* AND (% rdx) (% rcx) *)
  0x49; 0x29; 0xd1;        (* SUB (% r9) (% rdx) *)
  0x4d; 0x31; 0xc0;        (* XOR (% r8) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x13; 0x56; 0x08;  (* ADC (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x13; 0x46; 0x10;  (* ADC (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x13; 0x4e; 0x18;  (* ADC (% r9) (Memop Quadword (%% (rsi,24))) *)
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
  0x49; 0x0f; 0xac; 0xc1; 0x01;
                           (* SHRD (% r9) (% rax) (Imm8 (word 1)) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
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
  0xba; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 1)) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% rdx) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% rdx) (% rax) *)
  0x49; 0x01; 0xd0;        (* ADD (% r8) (% rdx) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967296)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x48; 0x83; 0xd8; 0x00;  (* SBB (% rax) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x49; 0x29; 0xc1;        (* SUB (% r9) (% rax) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0xff; 0xca;        (* DEC (% rdx) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x29; 0xc1;        (* SUB (% rcx) (% rax) *)
  0x49; 0x01; 0xd0;        (* ADD (% r8) (% rdx) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x49; 0x11; 0xc1;        (* ADC (% r9) (% rax) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x02;        (* MOV (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x0b; 0x42; 0x08;  (* OR (% rax) (Memop Quadword (%% (rdx,8))) *)
  0x48; 0x8b; 0x4a; 0x10;  (* MOV (% rcx) (Memop Quadword (%% (rdx,16))) *)
  0x48; 0x0b; 0x4a; 0x18;  (* OR (% rcx) (Memop Quadword (%% (rdx,24))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xc6;        (* AND (% rsi) (% rax) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x48; 0x19; 0xf6;        (* SBB (% rsi) (% rsi) *)
  0x48; 0xf7; 0xd6;        (* NOT (% rsi) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0xb9; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ecx) (Imm32 (word 4294967295)) *)
  0x48; 0x09; 0xf1;        (* OR (% rcx) (% rsi) *)
  0x49; 0x89; 0xf0;        (* MOV (% r8) (% rsi) *)
  0x49; 0xb9; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584321)) *)
  0x49; 0x09; 0xf1;        (* OR (% r9) (% rsi) *)
  0x48; 0x2b; 0x02;        (* SUB (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x1b; 0x4a; 0x08;  (* SBB (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x1b; 0x42; 0x10;  (* SBB (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x1b; 0x4a; 0x18;  (* SBB (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x48; 0x31; 0xf0;        (* XOR (% rax) (% rsi) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x31; 0xf1;        (* XOR (% rcx) (% rsi) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x49; 0x31; 0xf0;        (* XOR (% r8) (% rsi) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x31; 0xf1;        (* XOR (% r9) (% rsi) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x80; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%% (rax,0))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x58;  (* SUB (% rsp) (Imm8 (word 88)) *)
  0x48; 0x89; 0x7c; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rdi) *)
  0x48; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rcx) *)
  0x4c; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r8) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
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
  0x49; 0x11; 0xed;        (* ADC (% r13) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0x49; 0x11; 0xee;        (* ADC (% r14) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r15) *)
  0x48; 0x8b; 0x74; 0x24; 0x48;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x50;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,80))) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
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
  0x49; 0x11; 0xed;        (* ADC (% r13) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0x49; 0x11; 0xee;        (* ADC (% r14) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0xbf; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edi) (Imm32 (word 0)) *)
  0x4c; 0x03; 0x04; 0x24;  (* ADD (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x08;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x13; 0x54; 0x24; 0x10;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x13; 0x5c; 0x24; 0x18;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x13; 0x64; 0x24; 0x20;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x13; 0x74; 0x24; 0x30;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x13; 0x7c; 0x24; 0x38;
                           (* ADC (% r15) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x83; 0xd7; 0x00;  (* ADC (% rdi) (Imm8 (word 0)) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% r15) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% rdi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% rdi) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% rdi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% rdi) (% rbp) *)
  0x48; 0x89; 0xf8;        (* MOV (% rax) (% rdi) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x89; 0xc3;        (* MOV (% rbx) (% rax) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x48; 0x89; 0xf9;        (* MOV (% rcx) (% rdi) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0x29; 0xf8;        (* SUB (% rax) (% rdi) *)
  0x48; 0x01; 0xc8;        (* ADD (% rax) (% rcx) *)
  0x49; 0x01; 0xfc;        (* ADD (% r12) (% rdi) *)
  0x49; 0x11; 0xdd;        (* ADC (% r13) (% rbx) *)
  0x49; 0x11; 0xce;        (* ADC (% r14) (% rcx) *)
  0x49; 0x11; 0xc7;        (* ADC (% r15) (% rax) *)
  0xbf; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edi) (Imm32 (word 0)) *)
  0x48; 0x11; 0xff;        (* ADC (% rdi) (% rdi) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x4c; 0x01; 0xe0;        (* ADD (% rax) (% r12) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbx) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x11; 0xeb;        (* ADC (% rbx) (% r13) *)
  0x48; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm32 (word 4294967295)) *)
  0x4c; 0x11; 0xf1;        (* ADC (% rcx) (% r14) *)
  0xba; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967294)) *)
  0x4c; 0x11; 0xfa;        (* ADC (% rdx) (% r15) *)
  0x48; 0x83; 0xd7; 0xff;  (* ADC (% rdi) (Imm8 (word 255)) *)
  0x4c; 0x0f; 0x42; 0xe0;  (* CMOVB (% r12) (% rax) *)
  0x4c; 0x0f; 0x42; 0xeb;  (* CMOVB (% r13) (% rbx) *)
  0x4c; 0x0f; 0x42; 0xf1;  (* CMOVB (% r14) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xfa;  (* CMOVB (% r15) (% rdx) *)
  0x48; 0x8b; 0x74; 0x24; 0x40;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x89; 0x26;        (* MOV (Memop Quadword (%% (rsi,0))) (% r12) *)
  0x4c; 0x89; 0x6e; 0x08;  (* MOV (Memop Quadword (%% (rsi,8))) (% r13) *)
  0x4c; 0x89; 0x76; 0x10;  (* MOV (Memop Quadword (%% (rsi,16))) (% r14) *)
  0x4c; 0x89; 0x7e; 0x18;  (* MOV (Memop Quadword (%% (rsi,24))) (% r15) *)
  0x48; 0x83; 0xc4; 0x58;  (* ADD (% rsp) (Imm8 (word 88)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x58;  (* SUB (% rsp) (Imm8 (word 88)) *)
  0x48; 0x89; 0x7c; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rdi) *)
  0x48; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rcx) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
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
  0x49; 0x11; 0xed;        (* ADC (% r13) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0x49; 0x11; 0xee;        (* ADC (% r14) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r15) *)
  0x48; 0x8b; 0x74; 0x24; 0x48;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x76; 0x18;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xbb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% r8) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xbf; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edi) (Imm32 (word 0)) *)
  0x4c; 0x03; 0x04; 0x24;  (* ADD (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x08;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x13; 0x54; 0x24; 0x10;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x13; 0x5c; 0x24; 0x18;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x13; 0x64; 0x24; 0x20;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x13; 0x74; 0x24; 0x30;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x13; 0x7c; 0x24; 0x38;
                           (* ADC (% r15) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x83; 0xd7; 0x00;  (* ADC (% rdi) (Imm8 (word 0)) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% r15) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% rdi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% rdi) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% rdi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% rdi) (% rbp) *)
  0x48; 0x89; 0xf8;        (* MOV (% rax) (% rdi) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x89; 0xc3;        (* MOV (% rbx) (% rax) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x48; 0x89; 0xf9;        (* MOV (% rcx) (% rdi) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0x29; 0xf8;        (* SUB (% rax) (% rdi) *)
  0x48; 0x01; 0xc8;        (* ADD (% rax) (% rcx) *)
  0x49; 0x01; 0xfc;        (* ADD (% r12) (% rdi) *)
  0x49; 0x11; 0xdd;        (* ADC (% r13) (% rbx) *)
  0x49; 0x11; 0xce;        (* ADC (% r14) (% rcx) *)
  0x49; 0x11; 0xc7;        (* ADC (% r15) (% rax) *)
  0xbf; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edi) (Imm32 (word 0)) *)
  0x48; 0x11; 0xff;        (* ADC (% rdi) (% rdi) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x4c; 0x01; 0xe0;        (* ADD (% rax) (% r12) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbx) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x11; 0xeb;        (* ADC (% rbx) (% r13) *)
  0x48; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm32 (word 4294967295)) *)
  0x4c; 0x11; 0xf1;        (* ADC (% rcx) (% r14) *)
  0xba; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967294)) *)
  0x4c; 0x11; 0xfa;        (* ADC (% rdx) (% r15) *)
  0x48; 0x83; 0xd7; 0xff;  (* ADC (% rdi) (Imm8 (word 255)) *)
  0x4c; 0x0f; 0x42; 0xe0;  (* CMOVB (% r12) (% rax) *)
  0x4c; 0x0f; 0x42; 0xeb;  (* CMOVB (% r13) (% rbx) *)
  0x4c; 0x0f; 0x42; 0xf1;  (* CMOVB (% r14) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xfa;  (* CMOVB (% r15) (% rdx) *)
  0x48; 0x8b; 0x74; 0x24; 0x40;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x89; 0x26;        (* MOV (Memop Quadword (%% (rsi,0))) (% r12) *)
  0x4c; 0x89; 0x6e; 0x08;  (* MOV (Memop Quadword (%% (rsi,8))) (% r13) *)
  0x4c; 0x89; 0x76; 0x10;  (* MOV (Memop Quadword (%% (rsi,16))) (% r14) *)
  0x4c; 0x89; 0x7e; 0x18;  (* MOV (Memop Quadword (%% (rsi,24))) (% r15) *)
  0x48; 0x83; 0xc4; 0x58;  (* ADD (% rsp) (Imm8 (word 88)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x44; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x48;  (* SUB (% rsp) (Imm8 (word 72)) *)
  0x48; 0x89; 0x7c; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rdi) *)
  0x48; 0x89; 0xd7;        (* MOV (% rdi) (% rdx) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x76; 0x18;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xbb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% r8) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r15) *)
  0x48; 0x89; 0xfe;        (* MOV (% rsi) (% rdi) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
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
  0x49; 0x11; 0xed;        (* ADC (% r13) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0x49; 0x11; 0xee;        (* ADC (% r14) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0x31; 0xff;              (* XOR (% edi) (% edi) *)
  0x4d; 0x01; 0xc0;        (* ADD (% r8) (% r8) *)
  0x4d; 0x11; 0xc9;        (* ADC (% r9) (% r9) *)
  0x4d; 0x11; 0xd2;        (* ADC (% r10) (% r10) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x4d; 0x11; 0xe4;        (* ADC (% r12) (% r12) *)
  0x4d; 0x11; 0xed;        (* ADC (% r13) (% r13) *)
  0x4d; 0x11; 0xf6;        (* ADC (% r14) (% r14) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x48; 0x11; 0xff;        (* ADC (% rdi) (% rdi) *)
  0x4c; 0x03; 0x04; 0x24;  (* ADD (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x08;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x13; 0x54; 0x24; 0x10;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x13; 0x5c; 0x24; 0x18;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x13; 0x64; 0x24; 0x20;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x13; 0x74; 0x24; 0x30;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x13; 0x7c; 0x24; 0x38;
                           (* ADC (% r15) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x83; 0xd7; 0x00;  (* ADC (% rdi) (Imm8 (word 0)) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% r15) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% rdi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% rdi) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% rdi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% rdi) (% rbp) *)
  0x48; 0x89; 0xf8;        (* MOV (% rax) (% rdi) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x89; 0xc3;        (* MOV (% rbx) (% rax) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x48; 0x89; 0xf9;        (* MOV (% rcx) (% rdi) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0x29; 0xf8;        (* SUB (% rax) (% rdi) *)
  0x48; 0x01; 0xc8;        (* ADD (% rax) (% rcx) *)
  0x49; 0x01; 0xfc;        (* ADD (% r12) (% rdi) *)
  0x49; 0x11; 0xdd;        (* ADC (% r13) (% rbx) *)
  0x49; 0x11; 0xce;        (* ADC (% r14) (% rcx) *)
  0x49; 0x11; 0xc7;        (* ADC (% r15) (% rax) *)
  0xbf; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edi) (Imm32 (word 0)) *)
  0x48; 0x11; 0xff;        (* ADC (% rdi) (% rdi) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x4c; 0x01; 0xe0;        (* ADD (% rax) (% r12) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbx) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x11; 0xeb;        (* ADC (% rbx) (% r13) *)
  0x48; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm32 (word 4294967295)) *)
  0x4c; 0x11; 0xf1;        (* ADC (% rcx) (% r14) *)
  0xba; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967294)) *)
  0x4c; 0x11; 0xfa;        (* ADC (% rdx) (% r15) *)
  0x48; 0x83; 0xd7; 0xff;  (* ADC (% rdi) (Imm8 (word 255)) *)
  0x4c; 0x0f; 0x42; 0xe0;  (* CMOVB (% r12) (% rax) *)
  0x4c; 0x0f; 0x42; 0xeb;  (* CMOVB (% r13) (% rbx) *)
  0x4c; 0x0f; 0x42; 0xf1;  (* CMOVB (% r14) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xfa;  (* CMOVB (% r15) (% rdx) *)
  0x48; 0x8b; 0x74; 0x24; 0x40;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x89; 0x26;        (* MOV (Memop Quadword (%% (rsi,0))) (% r12) *)
  0x4c; 0x89; 0x6e; 0x08;  (* MOV (Memop Quadword (%% (rsi,8))) (% r13) *)
  0x4c; 0x89; 0x76; 0x10;  (* MOV (Memop Quadword (%% (rsi,16))) (% r14) *)
  0x4c; 0x89; 0x7e; 0x18;  (* MOV (Memop Quadword (%% (rsi,24))) (% r15) *)
  0x48; 0x83; 0xc4; 0x48;  (* ADD (% rsp) (Imm8 (word 72)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x76; 0x18;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xbb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% r8) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x4c; 0x03; 0x21;        (* ADD (% r12) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x13; 0x69; 0x08;  (* ADC (% r13) (Memop Quadword (%% (rcx,8))) *)
  0x4c; 0x13; 0x71; 0x10;  (* ADC (% r14) (Memop Quadword (%% (rcx,16))) *)
  0x4c; 0x13; 0x79; 0x18;  (* ADC (% r15) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x21;        (* ADD (% r12) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x13; 0x69; 0x08;  (* ADC (% r13) (Memop Quadword (%% (rcx,8))) *)
  0x4c; 0x13; 0x71; 0x10;  (* ADC (% r14) (Memop Quadword (%% (rcx,16))) *)
  0x4c; 0x13; 0x79; 0x18;  (* ADC (% r15) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% r15) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% rsi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% rsi) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% rsi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% rsi) (% rbp) *)
  0x48; 0x89; 0xf0;        (* MOV (% rax) (% rsi) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x89; 0xc3;        (* MOV (% rbx) (% rax) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x48; 0x89; 0xf1;        (* MOV (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x01; 0xc8;        (* ADD (% rax) (% rcx) *)
  0x49; 0x01; 0xf4;        (* ADD (% r12) (% rsi) *)
  0x49; 0x11; 0xdd;        (* ADC (% r13) (% rbx) *)
  0x49; 0x11; 0xce;        (* ADC (% r14) (% rcx) *)
  0x49; 0x11; 0xc7;        (* ADC (% r15) (% rax) *)
  0xbe; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 0)) *)
  0x48; 0x11; 0xf6;        (* ADC (% rsi) (% rsi) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x4c; 0x01; 0xe0;        (* ADD (% rax) (% r12) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbx) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x11; 0xeb;        (* ADC (% rbx) (% r13) *)
  0x48; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm32 (word 4294967295)) *)
  0x4c; 0x11; 0xf1;        (* ADC (% rcx) (% r14) *)
  0xba; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967294)) *)
  0x4c; 0x11; 0xfa;        (* ADC (% rdx) (% r15) *)
  0x48; 0x83; 0xd6; 0xff;  (* ADC (% rsi) (Imm8 (word 255)) *)
  0x4c; 0x0f; 0x42; 0xe0;  (* CMOVB (% r12) (% rax) *)
  0x4c; 0x0f; 0x42; 0xeb;  (* CMOVB (% r13) (% rbx) *)
  0x4c; 0x0f; 0x42; 0xf1;  (* CMOVB (% r14) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xfa;  (* CMOVB (% r15) (% rdx) *)
  0x4c; 0x89; 0x27;        (* MOV (Memop Quadword (%% (rdi,0))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r13) *)
  0x4c; 0x89; 0x77; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r15) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x76; 0x18;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xbb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% r8) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd8;
                           (* MULX4 (% rbx,% rax) (% rdx,% r8) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xd9;
                           (* MULX4 (% rbx,% rax) (% rdx,% r9) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% r15) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% rsi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% rsi) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xda;
                           (* MULX4 (% rbx,% rax) (% rdx,% r10) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% rax) (% rdx,% r11) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% rsi) (% rbp) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% rsi) (% rbp) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x4c; 0x01; 0xe0;        (* ADD (% rax) (% r12) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbx) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x11; 0xeb;        (* ADC (% rbx) (% r13) *)
  0x48; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm32 (word 4294967295)) *)
  0x4c; 0x11; 0xf1;        (* ADC (% rcx) (% r14) *)
  0xba; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967294)) *)
  0x4c; 0x11; 0xfa;        (* ADC (% rdx) (% r15) *)
  0x48; 0x83; 0xd6; 0xff;  (* ADC (% rsi) (Imm8 (word 255)) *)
  0x4c; 0x0f; 0x42; 0xe0;  (* CMOVB (% r12) (% rax) *)
  0x4c; 0x0f; 0x42; 0xeb;  (* CMOVB (% r13) (% rbx) *)
  0x4c; 0x0f; 0x42; 0xf1;  (* CMOVB (% r14) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xfa;  (* CMOVB (% r15) (% rdx) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x29; 0xe0;        (* SUB (% rax) (% r12) *)
  0x4c; 0x19; 0xeb;        (* SBB (% rbx) (% r13) *)
  0x4c; 0x19; 0xf1;        (* SBB (% rcx) (% r14) *)
  0x4c; 0x19; 0xfa;        (* SBB (% rdx) (% r15) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x5f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rcx) *)
  0x48; 0x89; 0x57; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rdx) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x03; 0x02;        (* ADD (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x13; 0x4a; 0x08;  (* ADC (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x13; 0x42; 0x10;  (* ADC (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x13; 0x4a; 0x18;  (* ADC (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0x49; 0x89; 0xd2;        (* MOV (% r10) (% rdx) *)
  0x41; 0x83; 0xe2; 0x01;  (* AND (% r10d) (Imm8 (word 1)) *)
  0x49; 0xbb; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm64 (word 18446744069414584320)) *)
  0x49; 0x21; 0xd3;        (* AND (% r11) (% rdx) *)
  0xbe; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967294)) *)
  0x48; 0x21; 0xd6;        (* AND (% rsi) (% rdx) *)
  0x4c; 0x01; 0xd0;        (* ADD (% rax) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x11; 0xf1;        (* ADC (% r9) (% rsi) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0xc3                     (* RET *)
]];;

let p256_montjscalarmul_mc,
    (p256_montjscalarmul_tabprog_data::_) =
  define_assert_relocs_from_elf "p256_montjscalarmul_mc"
    "x86/p256/p256_montjscalarmul.o"
    (fun b ADDR -> p256_montjscalarmul_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p256_montjscalarmul_tmc =
  define_trimmed "p256_montjscalarmul_tmc" p256_montjscalarmul_mc;;

let P256_MONTJSCALARMUL_EXEC = X86_MK_EXEC_RULE p256_montjscalarmul_tmc;;

(* ------------------------------------------------------------------------- *)
(* The local routines are a blob from the end of the main code to the end of *)
(* the text (0x27c of the trimmed code), with no relocations. jsm_rel_<r> is *)
(* the offset of routine r in the blob, jsm_off_<r> and jsm_len_<r> its      *)
(* offset in the object text and its length.                                 *)
(* ------------------------------------------------------------------------- *)

let jsm_off_digits = 640 and jsm_len_digits = 113 and jsm_rel_digits = 0;;
let jsm_off_table = 768 and jsm_len_table = 713 and jsm_rel_table = 128;;
let jsm_off_conj = 1536 and jsm_len_conj = 371 and jsm_rel_conj = 896;;
let jsm_off_planes = 1920 and jsm_len_planes = 65 and jsm_rel_planes = 1280;;
let jsm_off_transposeP = 2048 and jsm_len_transposeP = 1334 and jsm_rel_transposeP = 1408;;
let jsm_off_select = 3392 and jsm_len_select = 236 and jsm_rel_select = 2752;;
let jsm_off_selrows = 3648 and jsm_len_selrows = 647 and jsm_rel_selrows = 3008;;
let jsm_off_transposeS = 4352 and jsm_len_transposeS = 1334 and jsm_rel_transposeS = 3712;;
let jsm_off_start = 5696 and jsm_len_start = 234 and jsm_rel_start = 5056;;
let jsm_off_windows = 5952 and jsm_len_windows = 74 and jsm_rel_windows = 5312;;
let jsm_off_window = 6080 and jsm_len_window = 104 and jsm_rel_window = 5440;;
let jsm_off_dbltan = 6208 and jsm_len_dbltan = 146 and jsm_rel_dbltan = 5568;;
let jsm_off_dbl = 6400 and jsm_len_dbl = 108 and jsm_rel_dbl = 5760;;
let jsm_off_madd = 6528 and jsm_len_madd = 431 and jsm_rel_madd = 5888;;
let jsm_off_end = 6976 and jsm_len_end = 109 and jsm_rel_end = 6336;;
let jsm_off_mul = 7104 and jsm_len_mul = 578 and jsm_rel_mul = 6464;;
let jsm_off_sqr = 7744 and jsm_len_sqr = 534 and jsm_rel_sqr = 7104;;
let jsm_off_add = 8320 and jsm_len_add = 105 and jsm_rel_add = 7680;;
let jsm_off_sub = 8448 and jsm_len_sub = 77 and jsm_rel_sub = 7808;;
let jsm_off_neg = 8576 and jsm_len_neg = 91 and jsm_rel_neg = 7936;;
let jsm_off_half = 8704 and jsm_len_half = 85 and jsm_rel_half = 8064;;
let jsm_off_triple = 8832 and jsm_len_triple = 192 and jsm_rel_triple = 8192;;
let jsm_off_optneg = 9024 and jsm_len_optneg = 110 and jsm_rel_optneg = 8384;;
let jsm_off_dot = 9152 and jsm_len_dot = 1077 and jsm_rel_dot = 8512;;
let jsm_off_dotsq = 10240 and jsm_len_dotsq = 1008 and jsm_rel_dotsq = 9600;;
let jsm_off_sqr2dot = 11264 and jsm_len_sqr2dot = 1025 and jsm_rel_sqr2dot = 10624;;
let jsm_off_sqrplus = 12352 and jsm_len_sqrplus = 650 and jsm_rel_sqrplus = 11712;;
let jsm_off_negsqr = 13056 and jsm_len_negsqr = 597 and jsm_rel_negsqr = 12416;;
let jsm_off_lazyadd = 13696 and jsm_len_lazyadd = 89 and jsm_rel_lazyadd = 13056;;
let jsm_blob0 = 640 and jsm_textsize = 13785 and jsm_main_ret = 602;;
let jsm_loop_digits = 30 and jsm_jump_digits = 107;;
let jsm_loop_table = 147 and jsm_jumps_table = [253; 294; 339; 377; 461; 506; 558; 596; 645; 702];;
let jsm_loop_windows = 22 and jsm_jump_windows = 61;;
let jsm_table_at_triple = 226;;
let jsm_table_at_mul = 260;;
let jsm_table_at_sub = 305;;
let jsm_table_at_sqr = 350;;
let jsm_table_at_conj = 388;;
let jsm_table_at_add = 472;;
let jsm_table_at_dotsq = 517;;
let jsm_table_at_neg = 569;;
let jsm_table_at_sqr2dot = 604;;
let jsm_table_at_dot = 653;;
let jsm_table_at_end = 708;;

let jsm_text,_,_ = load_elf_x86 (load_file "x86/p256/p256_montjscalarmul.o");;

let jsm_sub name off len =
  define_word_list name (term_of_bytes (Bytes.sub jsm_text off len));;

let p256_montjscalarmul_routines_mc =
  jsm_sub "p256_montjscalarmul_routines_mc" jsm_blob0 (jsm_textsize - jsm_blob0);;

let P256_MONTJSCALARMUL_ROUTINES_EXEC = X86_MK_EXEC_RULE p256_montjscalarmul_routines_mc;;

let p256_montjscalarmul_dot_mc = jsm_sub "p256_montjscalarmul_dot_mc" jsm_off_dot jsm_len_dot;;
let P256_MONTJSCALARMUL_DOT_EXEC = X86_MK_CORE_EXEC_RULE p256_montjscalarmul_dot_mc;;
let p256_montjscalarmul_dotsq_mc = jsm_sub "p256_montjscalarmul_dotsq_mc" jsm_off_dotsq jsm_len_dotsq;;
let P256_MONTJSCALARMUL_DOTSQ_EXEC = X86_MK_CORE_EXEC_RULE p256_montjscalarmul_dotsq_mc;;
let p256_montjscalarmul_sqr2dot_mc = jsm_sub "p256_montjscalarmul_sqr2dot_mc" jsm_off_sqr2dot jsm_len_sqr2dot;;
let P256_MONTJSCALARMUL_SQR2DOT_EXEC = X86_MK_CORE_EXEC_RULE p256_montjscalarmul_sqr2dot_mc;;
let p256_montjscalarmul_sqrplus_mc = jsm_sub "p256_montjscalarmul_sqrplus_mc" jsm_off_sqrplus jsm_len_sqrplus;;
let P256_MONTJSCALARMUL_SQRPLUS_EXEC = X86_MK_CORE_EXEC_RULE p256_montjscalarmul_sqrplus_mc;;
let p256_montjscalarmul_negsqr_mc = jsm_sub "p256_montjscalarmul_negsqr_mc" jsm_off_negsqr jsm_len_negsqr;;
let P256_MONTJSCALARMUL_NEGSQR_EXEC = X86_MK_CORE_EXEC_RULE p256_montjscalarmul_negsqr_mc;;
let p256_montjscalarmul_lazyadd_mc = jsm_sub "p256_montjscalarmul_lazyadd_mc" jsm_off_lazyadd jsm_len_lazyadd;;
let P256_MONTJSCALARMUL_LAZYADD_EXEC = X86_MK_CORE_EXEC_RULE p256_montjscalarmul_lazyadd_mc;;


(* ------------------------------------------------------------------------- *)
(* The Montgomery reduction of the fused local routines (dot, dotsq, sqr2dot, *)
(* sqrplus, negsqr): two waves of two words on a 9-word value T in R8..R15   *)
(* and a top register (each wave adds q * p_256 for two low words q, by      *)
(* multiplications by 2^32 and 0xffffffff00000001, since -1/p_256 == 1 mod   *)
(* 2^64), giving a 5-word t with 2^256 * t == T and 2^256 * t < T + 2^256 *  *)
(* p_256. The tactic is for waves that start after state n0 (the waves are   *)
(* the steps n0 + 1 .. n0 + 40); tm is T, of which an identity tm =          *)
(* bignum_of_wordlist [...] must be among the assumptions.                   *)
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

let jsm_sv n = mk_var("sum_s"^string_of_int n,`:int64`);;

let jsm_reg_value r n asl =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let tm = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                           r),sv) in
  rand(concl(snd(find (fun (_,th) -> let c = concl th in
                                     is_eq c && lhand c = tm) asl)));;

let JSM_MWAVES_TAC execth n0 tm boundtac =
  let t5 = mk_comb(`bignum_of_wordlist`,
            mk_list(map (fun k -> jsm_sv(n0 + k)) [29;33;36;38;40],`:int64`)) in
  let tmb = subst [tm,`tT:num`] `tT < 3 * 2 EXP 512` in
  SUBGOAL_THEN tmb ASSUME_TAC THENL [boundtac; ALL_TAC] THEN
  W(fun (asl,w) ->
    let idth = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = tm) asl) in
    let ws = dest_list(rand(rhs(concl idth))) in
    let w8 = last ws in
    let w8b = subst [w8,`h:int64`] `val(h:int64) <= 2` in
    let q0 = jsm_reg_value `R8` n0 asl in
    let qq = mk_comb(`bignum_of_wordlist`,
               mk_list([q0; jsm_sv(n0+4); jsm_sv(n0+7); jsm_sv(n0+26)],`:int64`)) in
    let ident = subst [tm,`tT:num`; qq,`q:num`] `2 EXP 256 * t = tT + q * p_256` in
    let goal = subst [tm,`tT:num`]
     `2 EXP 256 * t < tT + 2 EXP 256 * p_256 /\ (2 EXP 256 * t == tT) (mod p_256)` in
    SUBGOAL_THEN w8b ASSUME_TAC THENL
     [UNDISCH_TAC tmb THEN SUBST1_TAC idth THEN REWRITE_TAC[bignum_of_wordlist] THEN
      MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64)) (butlast ws) THEN
      REWRITE_TAC[VAL_WORD_0; VAL_WORD_BITVAL] THEN ARITH_TAC;
      ALL_TAC] THEN
    X86_ACCSTEPS_TAC execth ((n0+1)--(n0+40)) ((n0+1)--(n0+40)) THEN
    ABBREV_TAC (mk_eq(`t:num`,t5)) THEN
    SUBGOAL_THEN ident ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = tm)) THEN
      EXPAND_TAC "t" THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist;
                  VAL_WORD_0; VAL_WORD_BITVAL; p_256] THEN
      FIRST_ASSUM((fun bth ->
        ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
          GEN_DECARRY_RULE [REWRITE_RULE[GSYM REAL_OF_NUM_LE; VAL_WORD_BITVAL] bth])) o
        check (fun th -> concl th = w8b)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
    SUBGOAL_THEN goal STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (fun th -> concl th = ident)) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_LCANCEL] THEN
        REWRITE_TAC[LT_MULT_RCANCEL] THEN
        CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[p_256] THEN ARITH_TAC];
        REWRITE_TAC[NUMBER_RULE `(a + q * p == a) (mod p)`]];
      ALL_TAC]);;

(* The fold of the top word t <= 3: the four words the code adds to the low *)
(* four words are t * (2^256 - p_256).                                       *)

let JSM_VAL_SMALL_CASES = prove
 (`!w:int64. val w <= 3 ==> w = word 0 \/ w = word 1 \/ w = word 2 \/ w = word 3`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(w:int64) = 0 \/ val w = 1 \/ val w = 2 \/ val w = 3` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let JSM_FOLD_LEMMA = prove
 (`!t:int64.
     val t <= 3
     ==> &(val t) +
         &2 pow 64 * &(val(word_neg(word_shl t 32):int64)) +
         &2 pow 128 * &18446744073709551615 * &(bitval(~(t = word 0))) +
         &2 pow 192 *
         &(val(word_add (word_sub (word_shl t 32) t)
                        (word_neg(word(bitval(~(t = word 0))))):int64)) =
         &(val t) *
         &26959946660873538059280334323183841250350249843923952699046031785985:real`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP JSM_VAL_SMALL_CASES) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* The 9-word sum of the kernels dot and dotsq: the first product stored in *)
(* the frame, the second in R8..R15, added in the steps n0 + 1 .. n0 + 8 and *)
(* the carry into the (zeroed) top register at n0 + 9: p1 + p2 equals the 9 *)
(* words (identities p1 = ..., p2 = ... among the assumptions).              *)

let JSM_SUM9_TAC execth n0 p1 p2 =
  let ws = mk_list(map (fun k -> jsm_sv(n0 + k)) (1--8) @
                   [mk_comb(`word:num->int64`,
                     mk_comb(`bitval`,mk_var("carry_s"^string_of_int(n0+8),`:bool`)))],
                   `:int64`) in
  let goal = mk_eq(mk_binop `(+):num->num->num` p1 p2,
                   mk_comb(`bignum_of_wordlist`,ws)) in
  X86_ACCSTEPS_TAC execth ((n0+1)--(n0+8)) ((n0+1)--(n0+9)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL; JSM_BITVAL_SMALL;
                              BITVAL_CLAUSES]) THEN
  SUBGOAL_THEN goal ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = p1
                            then SUBST1_TAC th else NO_TAC) THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = p2
                            then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];;

(* After the waves (state n1): the fold of the top word (n1 + 1 .. n1 + 15), *)
(* the correction (n1 + 16 .. n1 + 28), the reload of z from the frame if   *)
(* reload (one step), the stores and the final goal                          *)
(* bignum_from_memory (z,4) s = (inverse_mod p_256 (2 EXP 256) * tm) MOD    *)
(* p_256. boundtac proves tm < 3 * 2 EXP 512.                                *)

let JSM_C256 = `26959946660873538059280334323183841250350249843923952699046031785985`;;

let JSM_MFINAL_STAGES execth n1 tm reload =
  let sv k = jsm_sv(n1 + k) and cv k = mk_var("carry_s"^string_of_int(n1+k),`:bool`) in
  let top = sv 0 in
  let lw = [sv (-11); sv (-7); sv (-4); sv (-2)] in
  let bl = mk_comb(`bignum_of_wordlist`,mk_list(lw,`:int64`)) in
  let vvt = mk_comb(`bignum_of_wordlist`,
              mk_list([sv 10; sv 11; sv 12; sv 13;
                       mk_comb(`word:num->int64`,mk_comb(`bitval`,cv 13))],`:int64`)) in
  let rw = map (fun (a,b) -> mk_cond(`p_256 <= vv`,sv a,sv b))
               [17,10; 19,11; 21,12; 23,13] in
  let rt = mk_comb(`bignum_of_wordlist`,mk_list(rw,`:int64`)) in
  let nst = if reload then 5 else 4 in
  let tmb = subst [tm,`tT:num`] `tT < 3 * 2 EXP 512` in
  let tmlt = subst [tm,`tT:num`] `2 EXP 256 * t < tT + 2 EXP 256 * p_256` in
  let tmcong = subst [tm,`tT:num`] `(2 EXP 256 * t == tT) (mod p_256)` in
  [(* undo the rewriting of the products in the goal by their identities, *)
   (* then drop all the identities (non-variable = bignum_of_wordlist ..)   *)
  REPEAT(W(fun (asl,w) -> FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && can (term_match [] `bignum_of_wordlist l`) (rhs c) &&
       free_in (rhs c) w then REWRITE_TAC[GSYM th] else NO_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    is_eq c && not(is_var(lhs c)) &&
    can (term_match [] `bignum_of_wordlist l`) (rhs c)))) THEN
  SUBGOAL_THEN (subst [top,`h:int64`] `val(h:int64) <= 3`) ASSUME_TAC THENL
   [SUBGOAL_THEN `t < 4 * 2 EXP 256` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [tmlt; tmb] THEN REWRITE_TAC[p_256] THEN ARITH_TAC;
      EXPAND_TAC "t" THEN REWRITE_TAC[bignum_of_wordlist] THEN
      MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64)) lw THEN ARITH_TAC];
    ALL_TAC];
  (*** the fold ***)
  X86_ACCSTEPS_TAC execth (map (fun k -> n1 + k) [10;11;12;13]) ((n1+1)--(n1+15)) THEN
  ABBREV_TAC (mk_eq(`vv:num`,vvt)) THEN
  SUBGOAL_THEN (subst [bl,`l:num`; top,`h:int64`; JSM_C256,`c:num`]
                 `&vv:real = &l + &(val(h:int64)) * &c`) ASSUME_TAC THENL
   [EXPAND_TAC "vv" THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP JSM_FOLD_LEMMA th)]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];
  SUBGOAL_THEN `vv < 2 * p_256 /\ (vv == t) (mod p_256)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN (subst [bl,`l:num`; top,`h:int64`]
                  `t = l + 2 EXP 256 * val(h:int64) /\ l < 2 EXP 256`)
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN CONJ_TAC THENL
       [REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC; BOUNDER_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (subst [bl,`l:num`; top,`h:int64`; JSM_C256,`c:num`]
                  `vv = l + val(h:int64) * c`) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC (subst [top,`h:int64`] `val(h:int64) <= 3`) THEN
    UNDISCH_TAC (subst [bl,`l:num`] `l < 2 EXP 256`) THEN
    SPEC_TAC(top,`h:int64`) THEN SPEC_TAC(bl,`l:num`) THEN
    REWRITE_TAC[p_256; NUMBER_RULE
     `(a == b) (mod p) <=> (b == a) (mod p)`] THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ONCE_REWRITE_TAC[ARITH_RULE
       `l + 115792089237316195423570985008687907853269984665640564039457584007913129639936 * h =
        (l + h * 26959946660873538059280334323183841250350249843923952699046031785985) +
        h * 115792089210356248762697446949407573530086143415290314195533631308867097853951`] THEN
      REWRITE_TAC[MOD_MULT_ADD]];
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in is_eq c && lhs c = `&vv:real`))];
  (*** the correction ***)
  X86_ACCSTEPS_TAC execth (map (fun k -> n1 + k) [17;19;21;23;24])
    ((n1+16)--(n1+28)) THEN
  SUBGOAL_THEN (subst [cv 24,`c:bool`] `c <=> p_256 <= vv`) SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `320` THEN
    EXPAND_TAC "vv" THEN
    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC];
  SUBGOAL_THEN (mk_eq(rt,`vv MOD p_256`)) ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC [`256`; `if vv < p_256 then &vv:real else &vv - &p_256`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REWRITE_TAC[p_256] THEN ARITH_TAC;
      REWRITE_TAC[p_256] THEN ARITH_TAC;
      ALL_TAC;
      ASM_SIMP_TAC[MOD_CASES] THEN
      GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
      SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
    REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "vv" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256;
                VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];
  (*** the stores and the final value ***)
  X86_STEPS_TAC execth ((n1+29)--(n1+28+nst)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[];
  TRANS_TAC EQ_TRANS `vv MOD p_256` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `vv MOD p_256`)) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CONG] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!v t e i a p. (v == t) (mod p) /\ (e * t == a) (mod p) /\ (e * i == 1) (mod p)
                  ==> (v == i * a) (mod p)`) THEN
  MAP_EVERY EXISTS_TAC [`t:num`; `2 EXP 256`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV];;

let JSM_MFINAL_TAC execth n1 tm reload =
  EVERY(JSM_MFINAL_STAGES execth n1 tm reload);;

(* ------------------------------------------------------------------------- *)
(* The local routine lazyadd: z = a + b if a + b < 2^256, else a + b -       *)
(* p_256 (adding 2^256 - p_256 to the low 256 bits), for a <= p_256 and      *)
(* b < 2^256, so that z < 2^256 and z == a + b (mod p_256). The core (all    *)
(* but the return), then the subroutine form.                                *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_lazyadd_goal =
  subst [mk_small_numeral jsm_len_lazyadd,`len:num`;
         mk_small_numeral (jsm_len_lazyadd - 1),`endoff:num`]
 `!z x y m n pc.
        nonoverlapping (word pc,len) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p256_montjscalarmul_lazyadd_mc) /\
                  read RIP s = word pc /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,4) s = m /\
                  bignum_from_memory (y,4) s = n)
             (\s. read RIP s = word (pc + endoff) /\
                  (m <= p_256
                   ==> bignum_from_memory (z,4) s =
                       if m + n < 2 EXP 256 then m + n else (m + n) - p_256))
          (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,4)])`;;

let JSM_LAZYADD_ARITH = prove
 (`!m n lo c.
        m <= p_256 /\ n < 2 EXP 256 /\ lo < 2 EXP 256 /\
        m + n = 2 EXP 256 * bitval c + lo
        ==> (if m + n < 2 EXP 256 then m + n else (m + n) - p_256) =
            lo + bitval c *
                 26959946660873538059280334323183841250350249843923952699046031785985 /\
            lo + bitval c *
                 26959946660873538059280334323183841250350249843923952699046031785985 <
            2 EXP 256`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; p_256] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P256_MONTJSCALARMUL_LAZYADD_CORE = time prove
 (p256_montjscalarmul_lazyadd_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "m_" `read (memory :> bytes (x,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "n_" `read (memory :> bytes (y,8 * 4)) s0` THEN
  SUBGOAL_THEN `m < 2 EXP 256 /\ n < 2 EXP 256` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN CONJ_TAC THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  X86_ACCSTEPS_TAC P256_MONTJSCALARMUL_LAZYADD_EXEC (5--8) (1--8) THEN
  SUBGOAL_THEN
   `m + n =
    2 EXP 256 * bitval carry_s8 +
    bignum_of_wordlist [sum_s5; sum_s6; sum_s7; sum_s8]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ABBREV_TAC `lo = bignum_of_wordlist [sum_s5; sum_s6; sum_s7; sum_s8]` THEN
  SUBGOAL_THEN `lo < 2 EXP 256` ASSUME_TAC THENL
   [EXPAND_TAC "lo" THEN BOUNDER_TAC[]; ALL_TAC] THEN
  X86_STEPS_TAC P256_MONTJSCALARMUL_LAZYADD_EXEC (9--15) THEN
  X86_ACCSTEPS_TAC P256_MONTJSCALARMUL_LAZYADD_EXEC (16--19) (16--23) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `lo:num`; `carry_s8:bool`]
    JSM_LAZYADD_ARITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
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
  BOOL_CASES_TAC `carry_s8:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REAL_INTEGER_TAC);;

let P256_MONTJSCALARMUL_LAZYADD_CALL = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH p256_montjscalarmul_lazyadd_mc) (z,8 * 4) /\
        nonoverlapping (stackpointer,8) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p256_montjscalarmul_lazyadd_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,4) s = m /\
                  bignum_from_memory (y,4) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (m <= p_256
                   ==> bignum_from_memory (z,4) s =
                       if m + n < 2 EXP 256 then m + n else (m + n) - p_256))
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bignum(z,4)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC p256_montjscalarmul_lazyadd_mc
    P256_MONTJSCALARMUL_LAZYADD_CORE);;

(* ------------------------------------------------------------------------- *)
(* The local routine dot: z = (a * b + c * d) / 2^256 mod p_256 for inputs   *)
(* < 2^256. The core, from just after the frame setup (the pushes and sub    *)
(* rsp, 88) to just after the stores of the result: a * b stored in the      *)
(* frame, c * d with it added (9 words), the Montgomery waves, the fold of   *)
(* the top word and the final correction.                                    *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_dot_goal =
  subst [mk_small_numeral jsm_len_dot,`len:num`;
         mk_small_numeral (jsm_len_dot - 15),`endoff:num`]
 `!z x y u v a b c d pc stackpointer.
        ALL (nonoverlapping (stackpointer,88))
            [(word pc,len); (x,8 * 4); (y,8 * 4);
             (u,8 * 4); (v,8 * 4); (z,8 * 4)] /\
        nonoverlapping (word pc,len) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p256_montjscalarmul_dot_mc) /\
                  read RIP s = word(pc + 14) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y; u; v] s /\
                  bignum_from_memory (x,4) s = a /\
                  bignum_from_memory (y,4) s = b /\
                  bignum_from_memory (u,4) s = c /\
                  bignum_from_memory (v,4) s = d)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,4) s =
                  (inverse_mod p_256 (2 EXP 256) * (a * b + c * d)) MOD p_256)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                         memory :> bytes(stackpointer,88)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let jsm_dot_tacs = [
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `u:int64`; `v:int64`;
    `a:num`; `b:num`; `c:num`; `d:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES; ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (y,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "u_" `read (memory :> bytes (u,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "v_" `read (memory :> bytes (v,8 * 4)) s0`;
  (*** a * b, c * d ***)
  JSM_ACC_IDENTITY_TAC P256_MONTJSCALARMUL_DOT_EXEC (1--59) (1--59) ["a"; "b"]
   `a * b =
    bignum_of_wordlist
     [mullo_s7; sum_s18; sum_s33; sum_s48; sum_s51; sum_s54; sum_s57; sum_s59]`;
  X86_STEPS_TAC P256_MONTJSCALARMUL_DOT_EXEC (60--69);
  JSM_ACC_IDENTITY_TAC P256_MONTJSCALARMUL_DOT_EXEC (70--124) (70--124) ["c"; "d"]
   `c * d =
    bignum_of_wordlist
     [mullo_s72; sum_s83; sum_s98; sum_s113; sum_s116; sum_s119; sum_s122;
      sum_s124]`;
  (*** the 9-word sum ***)
  X86_STEPS_TAC P256_MONTJSCALARMUL_DOT_EXEC [125];
  JSM_SUM9_TAC P256_MONTJSCALARMUL_DOT_EXEC 125 `a * b` `c * d`;
  (*** the reduction ***)
  JSM_MWAVES_TAC P256_MONTJSCALARMUL_DOT_EXEC 134 `a * b + c * d`
   (MAP_EVERY EXPAND_TAC ["a";"b";"c";"d"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    BOUNDER_TAC[]);
  JSM_MFINAL_TAC P256_MONTJSCALARMUL_DOT_EXEC 174 `a * b + c * d` true];;

let P256_MONTJSCALARMUL_DOT_CORE = time prove
 (p256_montjscalarmul_dot_goal, EVERY jsm_dot_tacs);;

(* ------------------------------------------------------------------------- *)
(* The local routine dotsq: z = (a * b + c^2) / 2^256 mod p_256 for inputs *)
(* < 2^256. The core, from just after the frame setup (the pushes and sub    *)
(* rsp, 88) to just after the stores of the result: a * b stored in the      *)
(* frame, c^2 with it added (9 words), the Montgomery waves, the fold of     *)
(* the top word and the final correction.                                    *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_dotsq_goal =
  subst [mk_small_numeral jsm_len_dotsq,`len:num`;
         mk_small_numeral (jsm_len_dotsq - 15),`endoff:num`]
 `!z x y u a b c pc stackpointer.
        ALL (nonoverlapping (stackpointer,88))
            [(word pc,len); (x,8 * 4); (y,8 * 4);
             (u,8 * 4); (z,8 * 4)] /\
        nonoverlapping (word pc,len) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p256_montjscalarmul_dotsq_mc) /\
                  read RIP s = word(pc + 14) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y; u] s /\
                  bignum_from_memory (x,4) s = a /\
                  bignum_from_memory (y,4) s = b /\
                  bignum_from_memory (u,4) s = c)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,4) s =
                  (inverse_mod p_256 (2 EXP 256) * (a * b + c EXP 2)) MOD p_256)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                         memory :> bytes(stackpointer,88)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let jsm_dotsq_tacs = [
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `u:int64`;
    `a:num`; `b:num`; `c:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES; ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (y,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "u_" `read (memory :> bytes (u,8 * 4)) s0`;
  (*** a * b, c^2 ***)
  JSM_ACC_IDENTITY_TAC P256_MONTJSCALARMUL_DOTSQ_EXEC (1--58) (1--58) ["a"; "b"]
   `a * b =
    bignum_of_wordlist
     [mullo_s6; sum_s17; sum_s32; sum_s47; sum_s50; sum_s53; sum_s56; sum_s58]`;
  X86_STEPS_TAC P256_MONTJSCALARMUL_DOTSQ_EXEC (59--67);
  JSM_ACC_IDENTITY_TAC P256_MONTJSCALARMUL_DOTSQ_EXEC (68--109) (68--109) ["c"]
   `c EXP 2 =
    bignum_of_wordlist
     [mullo_s89; sum_s91; sum_s95; sum_s97; sum_s101; sum_s103; sum_s107;
      sum_s109]`;
  (*** the 9-word sum ***)
  X86_STEPS_TAC P256_MONTJSCALARMUL_DOTSQ_EXEC [110];
  JSM_SUM9_TAC P256_MONTJSCALARMUL_DOTSQ_EXEC 110 `a * b` `c EXP 2`;
  (*** the reduction ***)
  JSM_MWAVES_TAC P256_MONTJSCALARMUL_DOTSQ_EXEC 119 `a * b + c EXP 2`
   (MAP_EVERY EXPAND_TAC ["a";"b";"c"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    BOUNDER_TAC[]);
  JSM_MFINAL_TAC P256_MONTJSCALARMUL_DOTSQ_EXEC 159 `a * b + c EXP 2` true];;

let P256_MONTJSCALARMUL_DOTSQ_CORE = time prove
 (p256_montjscalarmul_dotsq_goal, EVERY jsm_dotsq_tacs);;

(* ------------------------------------------------------------------------- *)
(* The local routine sqr2dot: z = (a^2 + 2 * b * c) / 2^256 mod p_256 for   *)
(* inputs < 2^256. The core, from just after the frame setup (the pushes and *)
(* sub rsp, 72) to just after the stores of the result: a^2 stored in the    *)
(* frame, b * c doubled (top word in RDI) with it added (9 words), the       *)
(* Montgomery waves, the fold of the top word and the final correction.      *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_sqr2dot_goal =
  subst [mk_small_numeral jsm_len_sqr2dot,`len:num`;
         mk_small_numeral (jsm_len_sqr2dot - 15),`endoff:num`]
 `!z x y u a b c pc stackpointer.
        ALL (nonoverlapping (stackpointer,72))
            [(word pc,len); (x,8 * 4); (y,8 * 4); (u,8 * 4); (z,8 * 4)] /\
        nonoverlapping (word pc,len) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p256_montjscalarmul_sqr2dot_mc) /\
                  read RIP s = word(pc + 14) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y; u] s /\
                  bignum_from_memory (x,4) s = a /\
                  bignum_from_memory (y,4) s = b /\
                  bignum_from_memory (u,4) s = c)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,4) s =
                  (inverse_mod p_256 (2 EXP 256) * (a EXP 2 + 2 * b * c)) MOD p_256)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                         memory :> bytes(stackpointer,72)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let jsm_sqr2dot_tacs = [
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `u:int64`;
    `a:num`; `b:num`; `c:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES; ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (y,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "u_" `read (memory :> bytes (u,8 * 4)) s0`;
  (*** a^2, b * c ***)
  X86_STEPS_TAC P256_MONTJSCALARMUL_SQR2DOT_EXEC (1--2);
  JSM_ACC_IDENTITY_TAC P256_MONTJSCALARMUL_SQR2DOT_EXEC (3--44) (3--44) ["a"]
   `a EXP 2 =
    bignum_of_wordlist
     [mullo_s24; sum_s26; sum_s30; sum_s32; sum_s36; sum_s38; sum_s42; sum_s44]`;
  X86_STEPS_TAC P256_MONTJSCALARMUL_SQR2DOT_EXEC (45--53);
  JSM_ACC_IDENTITY_TAC P256_MONTJSCALARMUL_SQR2DOT_EXEC (54--108) (54--108) ["b"; "c"]
   `b * c =
    bignum_of_wordlist
     [mullo_s56; sum_s67; sum_s82; sum_s97; sum_s100; sum_s103; sum_s106;
      sum_s108]`;
  (*** 2 * b * c (top word in RDI) plus a^2: the 9-word sum ***)
  X86_STEPS_TAC P256_MONTJSCALARMUL_SQR2DOT_EXEC [109];
  X86_ACCSTEPS_TAC P256_MONTJSCALARMUL_SQR2DOT_EXEC ((110--117) @ (119--127)) (110--127);
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL; JSM_BITVAL_SMALL;
                              BITVAL_CLAUSES]);
  SUBGOAL_THEN
   `a EXP 2 + 2 * b * c =
    bignum_of_wordlist
     [sum_s119; sum_s120; sum_s121; sum_s122; sum_s123; sum_s124; sum_s125;
      sum_s126; sum_s127]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MULT_ASSOC] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `a EXP 2`
                            then SUBST1_TAC th else NO_TAC) THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `b * c`
                            then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];
  (*** the reduction ***)
  JSM_MWAVES_TAC P256_MONTJSCALARMUL_SQR2DOT_EXEC 127 `a EXP 2 + 2 * b * c`
   (MAP_EVERY EXPAND_TAC ["a";"b";"c"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    BOUNDER_TAC[]);
  JSM_MFINAL_TAC P256_MONTJSCALARMUL_SQR2DOT_EXEC 167 `a EXP 2 + 2 * b * c` true];;

let P256_MONTJSCALARMUL_SQR2DOT_CORE = time prove
 (p256_montjscalarmul_sqr2dot_goal, EVERY jsm_sqr2dot_tacs);;

(* ------------------------------------------------------------------------- *)
(* The local routine sqrplus: z = (a^2 / 2^256 + 2 * s) mod p_256 for       *)
(* inputs < 2^256. The core, from just after the pushes to just after the    *)
(* stores of the result: the square of a with 2 * s added to its upper four  *)
(* words (9 words), the Montgomery waves, the fold of the top word and the   *)
(* final correction. The value is stated as (a^2 + 2^257 * b) / 2^256.       *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_sqrplus_goal =
  subst [mk_small_numeral jsm_len_sqrplus,`len:num`;
         mk_small_numeral (jsm_len_sqrplus - 11),`endoff:num`]
 `!z x y a b pc.
        nonoverlapping (word pc,len) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p256_montjscalarmul_sqrplus_mc) /\
                  read RIP s = word(pc + 10) /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,4) s = a /\
                  bignum_from_memory (y,4) s = b)
             (\s. read RIP s = word (pc + endoff) /\
                  bignum_from_memory (z,4) s =
                  (inverse_mod p_256 (2 EXP 256) * (a EXP 2 + 2 * 2 EXP 256 * b))
                  MOD p_256)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 4)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let jsm_sqrplus_tacs = [
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `a:num`; `b:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (y,8 * 4)) s0`;
  X86_STEPS_TAC P256_MONTJSCALARMUL_SQRPLUS_EXEC [1];
  JSM_ACC_IDENTITY_TAC P256_MONTJSCALARMUL_SQRPLUS_EXEC (2--43) (2--43) ["a"]
   `a EXP 2 =
    bignum_of_wordlist
     [mullo_s23; sum_s25; sum_s29; sum_s31; sum_s35; sum_s37; sum_s41; sum_s43]`;
  (*** 2 * s added to the upper words: the 9-word sum ***)
  X86_STEPS_TAC P256_MONTJSCALARMUL_SQRPLUS_EXEC [44];
  X86_ACCSTEPS_TAC P256_MONTJSCALARMUL_SQRPLUS_EXEC ((45--48) @ (50--54)) (45--54);
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL; JSM_BITVAL_SMALL;
                              BITVAL_CLAUSES]);
  SUBGOAL_THEN
   `a EXP 2 + 2 * 2 EXP 256 * b =
    bignum_of_wordlist
     [mullo_s23; sum_s25; sum_s29; sum_s31; sum_s50; sum_s51; sum_s52; sum_s53;
      sum_s54]`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `a EXP 2`
                            then SUBST1_TAC th else NO_TAC) THEN
    EXPAND_TAC "b" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];
  (*** the reduction ***)
  JSM_MWAVES_TAC P256_MONTJSCALARMUL_SQRPLUS_EXEC 54 `a EXP 2 + 2 * 2 EXP 256 * b`
   (MAP_EVERY EXPAND_TAC ["a";"b"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    BOUNDER_TAC[]);
  JSM_MFINAL_TAC P256_MONTJSCALARMUL_SQRPLUS_EXEC 94 `a EXP 2 + 2 * 2 EXP 256 * b` false];;

let P256_MONTJSCALARMUL_SQRPLUS_CORE = time prove
 (p256_montjscalarmul_sqrplus_goal, EVERY jsm_sqrplus_tacs);;

(* ------------------------------------------------------------------------- *)
(* The local routine negsqr: z = p_256 - (a^2 / 2^256 mod p_256), in        *)
(* (0,p_256], for a < p_256. The core, from just after the pushes to just    *)
(* after the stores: the square of a, the Montgomery waves (with a zero top  *)
(* word), the final correction and the negation.                            *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_negsqr_goal =
  subst [mk_small_numeral jsm_len_negsqr,`len:num`;
         mk_small_numeral (jsm_len_negsqr - 11),`endoff:num`]
 `!z x a pc.
        nonoverlapping (word pc,len) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p256_montjscalarmul_negsqr_mc) /\
                  read RIP s = word(pc + 10) /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = a)
             (\s. read RIP s = word (pc + endoff) /\
                  (a < p_256
                   ==> bignum_from_memory (z,4) s =
                       p_256 - (inverse_mod p_256 (2 EXP 256) * a EXP 2) MOD p_256))
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 4)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let jsm_negsqr_tacs = [
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `a:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 4)) s0`;
  JSM_ACC_IDENTITY_TAC P256_MONTJSCALARMUL_NEGSQR_EXEC (1--42) (1--42) ["a"]
   `a EXP 2 =
    bignum_of_wordlist
     [mullo_s22; sum_s24; sum_s28; sum_s30; sum_s34; sum_s36; sum_s40; sum_s42;
      word 0]`;
  X86_STEPS_TAC P256_MONTJSCALARMUL_NEGSQR_EXEC [43];
  JSM_MWAVES_TAC P256_MONTJSCALARMUL_NEGSQR_EXEC 43 `a EXP 2`
   (EXPAND_TAC "a" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[]);
  ASM_CASES_TAC `a < p_256` THENL
   [ALL_TAC; X86_STEPS_TAC P256_MONTJSCALARMUL_NEGSQR_EXEC (84--108) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];
  SUBGOAL_THEN `t < 2 * p_256` ASSUME_TAC THENL
   [SUBGOAL_THEN `a EXP 2 < p_256 * p_256` MP_TAC THENL
     [REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `2 EXP 256 * t < a EXP 2 + 2 EXP 256 * p_256` THEN
      REWRITE_TAC[p_256] THEN ARITH_TAC];
    ALL_TAC];
  (*** the correction ***)
  X86_ACCSTEPS_TAC P256_MONTJSCALARMUL_NEGSQR_EXEC [85;87;89;91;92] (84--96);
  SUBGOAL_THEN `carry_s92 <=> p_256 <= t` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `320` THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC];
  SUBGOAL_THEN
   `bignum_of_wordlist
     [if p_256 <= t then sum_s85 else sum_s72;
      if p_256 <= t then sum_s87 else sum_s76;
      if p_256 <= t then sum_s89 else sum_s79;
      if p_256 <= t then sum_s91 else sum_s81] = t MOD p_256`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC [`256`; `if t < p_256 then &t:real else &t - &p_256`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REWRITE_TAC[p_256] THEN ARITH_TAC;
      REWRITE_TAC[p_256] THEN ARITH_TAC;
      ALL_TAC;
      ASM_SIMP_TAC[MOD_CASES] THEN
      GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
      SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
    REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];
  ABBREV_TAC
   `r = bignum_of_wordlist
     [if p_256 <= t then sum_s85 else sum_s72;
      if p_256 <= t then sum_s87 else sum_s76;
      if p_256 <= t then sum_s89 else sum_s79;
      if p_256 <= t then sum_s91 else sum_s81]`;
  SUBGOAL_THEN `r = (inverse_mod p_256 (2 EXP 256) * a EXP 2) MOD p_256` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `r:num` &&
                             rhs(concl th) = `t MOD p_256` then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[GSYM CONG] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (NUMBER_RULE
       `(e * t == a) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a) (mod p)`) o
       check (fun th -> concl th = `(2 EXP 256 * t == a EXP 2) (mod p_256)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];
  SUBGOAL_THEN `r < p_256` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ; p_256] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC];
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `r = t MOD p_256`));
  (*** the negation and the stores ***)
  X86_ACCSTEPS_TAC P256_MONTJSCALARMUL_NEGSQR_EXEC [101;102;103;104] (97--108);
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
  REPEAT(W(fun (asl,w) -> FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && can (term_match [] `bignum_of_wordlist l`) (rhs c) &&
       free_in (rhs c) w then REWRITE_TAC[GSYM th] else NO_TAC)));
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `r:num` &&
                             is_comb(rhs(concl th))
                          then SUBST1_TAC(SYM th) else NO_TAC);
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[];
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE];
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POS];
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    MATCH_MP_TAC(REAL_ARITH `r:real < p ==> &0 <= p - r`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    MATCH_MP_TAC(REAL_ARITH `&0 <= r /\ p:real < q ==> p - r < q`) THEN
    REWRITE_TAC[REAL_POS; p_256] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC];
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `r:num`)) THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_CASES_TAC `p_256 <= t` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_256] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];;

let P256_MONTJSCALARMUL_NEGSQR_CORE = time prove
 (p256_montjscalarmul_negsqr_goal, EVERY jsm_negsqr_tacs);;

let P256_MONTJSCALARMUL_DOT_CALL = time prove
 (`!z x y u v a b c d pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 136),144))
            [(word pc,LENGTH p256_montjscalarmul_dot_mc); (x,8 * 4); (y,8 * 4); (u,8 * 4); (v,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word pc,LENGTH p256_montjscalarmul_dot_mc);
             (word_sub stackpointer (word 136),144)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p256_montjscalarmul_dot_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y; u; v] s /\
                  bignum_from_memory (x,4) s = a /\
                  bignum_from_memory (y,4) s = b /\
                  bignum_from_memory (u,4) s = c /\
                  bignum_from_memory (v,4) s = d)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,4) s =
                  (inverse_mod p_256 (2 EXP 256) * (a * b + c * d)) MOD p_256)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                         memory :> bytes(word_sub stackpointer (word 136),136)])`,
  X86_PROMOTE_RETURN_STACK_TAC p256_montjscalarmul_dot_mc
    P256_MONTJSCALARMUL_DOT_CORE `[RBX; RBP; R12; R13; R14; R15]` 136);;

let P256_MONTJSCALARMUL_DOTSQ_CALL = time prove
 (`!z x y u a b c pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 136),144))
            [(word pc,LENGTH p256_montjscalarmul_dotsq_mc); (x,8 * 4); (y,8 * 4); (u,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word pc,LENGTH p256_montjscalarmul_dotsq_mc);
             (word_sub stackpointer (word 136),144)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p256_montjscalarmul_dotsq_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y; u] s /\
                  bignum_from_memory (x,4) s = a /\
                  bignum_from_memory (y,4) s = b /\
                  bignum_from_memory (u,4) s = c)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,4) s =
                  (inverse_mod p_256 (2 EXP 256) * (a * b + c EXP 2)) MOD p_256)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                         memory :> bytes(word_sub stackpointer (word 136),136)])`,
  X86_PROMOTE_RETURN_STACK_TAC p256_montjscalarmul_dotsq_mc
    P256_MONTJSCALARMUL_DOTSQ_CORE `[RBX; RBP; R12; R13; R14; R15]` 136);;

let P256_MONTJSCALARMUL_SQR2DOT_CALL = time prove
 (`!z x y u a b c pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 120),128))
            [(word pc,LENGTH p256_montjscalarmul_sqr2dot_mc); (x,8 * 4); (y,8 * 4); (u,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word pc,LENGTH p256_montjscalarmul_sqr2dot_mc);
             (word_sub stackpointer (word 120),128)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p256_montjscalarmul_sqr2dot_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y; u] s /\
                  bignum_from_memory (x,4) s = a /\
                  bignum_from_memory (y,4) s = b /\
                  bignum_from_memory (u,4) s = c)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,4) s =
                  (inverse_mod p_256 (2 EXP 256) * (a EXP 2 + 2 * b * c)) MOD p_256)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                         memory :> bytes(word_sub stackpointer (word 120),120)])`,
  X86_PROMOTE_RETURN_STACK_TAC p256_montjscalarmul_sqr2dot_mc
    P256_MONTJSCALARMUL_SQR2DOT_CORE `[RBX; RBP; R12; R13; R14; R15]` 120);;

let P256_MONTJSCALARMUL_SQRPLUS_CALL = time prove
 (`!z x y a b pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 48),56))
            [(word pc,LENGTH p256_montjscalarmul_sqrplus_mc); (x,8 * 4); (y,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word pc,LENGTH p256_montjscalarmul_sqrplus_mc);
             (word_sub stackpointer (word 48),56)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p256_montjscalarmul_sqrplus_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,4) s = a /\
                  bignum_from_memory (y,4) s = b)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,4) s =
                  (inverse_mod p_256 (2 EXP 256) * (a EXP 2 + 2 * 2 EXP 256 * b)) MOD p_256)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                         memory :> bytes(word_sub stackpointer (word 48),48)])`,
  X86_PROMOTE_RETURN_STACK_TAC p256_montjscalarmul_sqrplus_mc
    P256_MONTJSCALARMUL_SQRPLUS_CORE `[RBX; RBP; R12; R13; R14; R15]` 48);;

let P256_MONTJSCALARMUL_NEGSQR_CALL = time prove
 (`!z x a pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 48),56))
            [(word pc,LENGTH p256_montjscalarmul_negsqr_mc); (x,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word pc,LENGTH p256_montjscalarmul_negsqr_mc);
             (word_sub stackpointer (word 48),56)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p256_montjscalarmul_negsqr_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = a)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (a < p_256
                   ==> bignum_from_memory (z,4) s =
                       p_256 - (inverse_mod p_256 (2 EXP 256) * a EXP 2) MOD p_256))
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                         memory :> bytes(word_sub stackpointer (word 48),48)])`,
  X86_PROMOTE_RETURN_STACK_TAC p256_montjscalarmul_negsqr_mc
    P256_MONTJSCALARMUL_NEGSQR_CORE `[RBX; RBP; R12; R13; R14; R15]` 48);;

(* ------------------------------------------------------------------------- *)
(* The calls of the local field routines in the call-sequence routines       *)
(* (conj, table, start, dbltan, dbl, madd, end): each call is a few lea/mov  *)
(* instructions and a call, then the callee's theorem (X86_SUBROUTINE_SIM_TAC),*)
(* then the output slot is named and its node fact (&v = p256_jsm_<op> args, *)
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

let JSM_MUL_TH = JSM_SHARP_STACK BIGNUM_MONTMUL_P256_NOIBT_SUBROUTINE_CORRECT
  (bignum_montmul_p256_tmc, BIGNUM_MONTMUL_P256_CORRECT, 40, `[RBX; R12; R13; R14; R15]`);;
let JSM_SQR_TH = JSM_SHARP_STACK BIGNUM_MONTSQR_P256_NOIBT_SUBROUTINE_CORRECT
  (bignum_montsqr_p256_tmc, BIGNUM_MONTSQR_P256_CORRECT, 48, jsm_all6);;
let JSM_ADD_TH = JSM_SHARP_NOSTACK BIGNUM_ADD_P256_NOIBT_SUBROUTINE_CORRECT
  (bignum_add_p256_tmc, BIGNUM_ADD_P256_CORRECT);;
let JSM_SUB_TH = JSM_SHARP_NOSTACK BIGNUM_SUB_P256_NOIBT_SUBROUTINE_CORRECT
  (bignum_sub_p256_tmc, BIGNUM_SUB_P256_CORRECT);;
let JSM_NEG_TH = JSM_SHARP_NOSTACK BIGNUM_NEG_P256_NOIBT_SUBROUTINE_CORRECT
  (bignum_neg_p256_tmc, BIGNUM_NEG_P256_CORRECT);;
let JSM_HALF_TH = JSM_SHARP_NOSTACK BIGNUM_HALF_P256_NOIBT_SUBROUTINE_CORRECT
  (bignum_half_p256_tmc, BIGNUM_HALF_P256_CORRECT);;
let JSM_TRIPLE_TH = JSM_SHARP_NOSTACK BIGNUM_TRIPLE_P256_NOIBT_SUBROUTINE_CORRECT
  (bignum_triple_p256_tmc, BIGNUM_TRIPLE_P256_CORRECT);;
let JSM_OPTNEG_TH = JSM_SHARP_NOSTACK BIGNUM_OPTNEG_P256_NOIBT_SUBROUTINE_CORRECT
  (bignum_optneg_p256_tmc, BIGNUM_OPTNEG_P256_CORRECT);;
let JSM_DOT_TH = JSM_SHARP_STACK P256_MONTJSCALARMUL_DOT_CALL
  (p256_montjscalarmul_dot_mc, P256_MONTJSCALARMUL_DOT_CORE, 136, jsm_all6);;
let JSM_DOTSQ_TH = JSM_SHARP_STACK P256_MONTJSCALARMUL_DOTSQ_CALL
  (p256_montjscalarmul_dotsq_mc, P256_MONTJSCALARMUL_DOTSQ_CORE, 136, jsm_all6);;
let JSM_SQR2DOT_TH = JSM_SHARP_STACK P256_MONTJSCALARMUL_SQR2DOT_CALL
  (p256_montjscalarmul_sqr2dot_mc, P256_MONTJSCALARMUL_SQR2DOT_CORE, 120, jsm_all6);;
let JSM_SQRPLUS_TH = JSM_SHARP_STACK P256_MONTJSCALARMUL_SQRPLUS_CALL
  (p256_montjscalarmul_sqrplus_mc, P256_MONTJSCALARMUL_SQRPLUS_CORE, 48, jsm_all6);;
let JSM_NEGSQR_TH = JSM_SHARP_STACK P256_MONTJSCALARMUL_NEGSQR_CALL
  (p256_montjscalarmul_negsqr_mc, P256_MONTJSCALARMUL_NEGSQR_CORE, 48, jsm_all6);;
let JSM_LAZYADD_TH = JSM_SHARP_NOSTACK P256_MONTJSCALARMUL_LAZYADD_CALL
  (p256_montjscalarmul_lazyadd_mc, P256_MONTJSCALARMUL_LAZYADD_CORE);;

(* For each operation: the callee offset in the routines blob, its code, its
   theorem, the number of pointer arguments (including the output) and the
   stack it uses below the return address. *)

let jsm_callee op =
  match op with
    "mul" -> jsm_rel_mul,bignum_montmul_p256_tmc,JSM_MUL_TH,3
  | "sqr" -> jsm_rel_sqr,bignum_montsqr_p256_tmc,JSM_SQR_TH,2
  | "add" -> jsm_rel_add,bignum_add_p256_tmc,JSM_ADD_TH,3
  | "sub" -> jsm_rel_sub,bignum_sub_p256_tmc,JSM_SUB_TH,3
  | "neg" -> jsm_rel_neg,bignum_neg_p256_tmc,JSM_NEG_TH,2
  | "half" -> jsm_rel_half,bignum_half_p256_tmc,JSM_HALF_TH,2
  | "triple" -> jsm_rel_triple,bignum_triple_p256_tmc,JSM_TRIPLE_TH,2
  | "dot" -> jsm_rel_dot,p256_montjscalarmul_dot_mc,JSM_DOT_TH,5
  | "dotsq" -> jsm_rel_dotsq,p256_montjscalarmul_dotsq_mc,JSM_DOTSQ_TH,4
  | "sqr2dot" -> jsm_rel_sqr2dot,p256_montjscalarmul_sqr2dot_mc,JSM_SQR2DOT_TH,4
  | "sqrplus" -> jsm_rel_sqrplus,p256_montjscalarmul_sqrplus_mc,JSM_SQRPLUS_TH,3
  | "negsqr" -> jsm_rel_negsqr,p256_montjscalarmul_negsqr_mc,JSM_NEGSQR_TH,2
  | "lazyadd" -> jsm_rel_lazyadd,p256_montjscalarmul_lazyadd_mc,JSM_LAZYADD_TH,3
  | "optneg" -> jsm_rel_optneg,bignum_optneg_p256_tmc,JSM_OPTNEG_TH,3
  | _ -> failwith "jsm_callee";;

let jsm_ilist op off =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  let rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                             r),`s:x86state`) in
  let mem r = subst [rd r,`a:int64`] `read(memory :> bytes(a,8 * 4)) s` in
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
   (`inverse_mod p_256 2 = (p_256 + 1) DIV 2`,
    REWRITE_TAC[p_256] THEN CONV_TAC(LAND_CONV INVERSE_MOD_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV) in
  prove
   (`!n. (inverse_mod p_256 2 * n) MOD p_256 =
         (n * ((p_256 + 1) DIV 2)) MOD p_256`,
    GEN_TAC THEN REWRITE_TAC[lemma] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN REFL_TAC);;

let JSM_MOD_P256_LT = prove
 (`!x. x MOD p_256 < p_256`,
  REWRITE_TAC[MOD_LT_EQ; p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let JSM_REM_P256_LT = prove
 (`!x v. &v = x rem &p_256 ==> v < p_256`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_REM THEN
  REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV);;

(* &(p - n MOD p) and &((p - n) MOD p) and the lazy sum in int form *)

let JSM_NEGSQR_INT = prove
 (`!x. &(p_256 - x MOD p_256):int = &p_256 - &(x MOD p_256)`,
  GEN_TAC THEN MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN
  MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[JSM_MOD_P256_LT]);;

let JSM_NEG_INT = prove
 (`!n. n <= p_256 ==> &((p_256 - n) MOD p_256):int = (&p_256 - &n) rem &p_256`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB]);;

let JSM_LAZYADD_INT = prove
 (`!m n. &(if m + n < 2 EXP 256 then m + n else (m + n) - p_256):int =
         if (&m + &n:int) < &2 pow 256 then &m + &n else &m + &n - &p_256`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `a + b - c:int = (a + b) - c`] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[p_256] THEN ARITH_TAC);;

let JSM_SQRPLUS_NUM = prove
 (`!a s. (inverse_mod p_256 (2 EXP 256) * (a EXP 2 + 2 * 2 EXP 256 * s)) MOD p_256 =
         (inverse_mod p_256 (2 EXP 256) * a EXP 2 + 2 * s) MOD p_256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CONG] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `(i * e == 1) (mod p)
    ==> (i * (a + 2 * e * s) == i * a + 2 * s) (mod p)`) THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let jsm_op_def op =
  match op with
    "mul" -> p256_jsm_mul | "sqr" -> p256_jsm_sqr | "add" -> p256_jsm_add
  | "sub" -> p256_jsm_sub | "neg" -> p256_jsm_neg | "half" -> p256_jsm_half
  | "triple" -> p256_jsm_triple | "dot" -> p256_jsm_dot
  | "dotsq" -> p256_jsm_dotsq | "sqr2dot" -> p256_jsm_sqr2dot
  | "sqrplus" -> p256_jsm_sqrplus | "negsqr" -> p256_jsm_negsqr
  | "lazyadd" -> p256_jsm_lazyadd | _ -> failwith "jsm_op_def";;

let JSM_NODE_RULE op =
  let rewr = GEN_REWRITE_RULE (RAND_CONV o TOP_DEPTH_CONV)
   [GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
    GSYM INT_OF_NUM_POW]
  and fold = GEN_REWRITE_RULE RAND_CONV [GSYM(jsm_op_def op)] in
  fun th ->
    let l,r = dest_eq(concl th) in
    if type_of l = `:int` then fold th else
    let th1 = AP_TERM `(&):num->int` (CONV_RULE(RAND_CONV
                (TRY_CONV(REWR_CONV JSM_INVERSE_MOD_2) THENC
                 TRY_CONV(REWR_CONV JSM_SQRPLUS_NUM))) th) in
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
      (ARITH_RULE(subst [rand(rand c),`x:num`] `p_256 - x <= p_256`))] else
  let lt = if op = "sub" then MATCH_MP JSM_REM_P256_LT th
           else REWRITE_RULE[GSYM th] (SPEC (lhand(rand c)) JSM_MOD_P256_LT) in
  [lt; MATCH_MP LT_IMP_LE lt];;

let jsm_reg_value r n asl =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let tm = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                           r),sv) in
  rand(concl(snd(find (fun (_,th) -> let c = concl th in
                                     is_eq c && lhand c = tm) asl)));;

(* The library Montgomery multiplication and squaring state their results
   under a * b <= 2^256 * p_256 (a^2 <= 2^256 * p_256): discharged from the
   bounds x < p_256 or x <= p_256 of the operands among the assumptions. *)

let JSM_MONT_BOUND = prove
 (`!x y. x <= p_256 /\ y <= p_256 ==> x * y <= 2 EXP 256 * p_256`,
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `p_256 * p_256` THEN
  ASM_SIMP_TAC[LE_MULT2] THEN REWRITE_TAC[LE_MULT_RCANCEL; p_256] THEN
  ARITH_TAC);;

let JSM_MONT_BOUND_SQ = prove
 (`!x. x <= p_256 ==> x EXP 2 <= 2 EXP 256 * p_256`,
  REWRITE_TAC[EXP_2] THEN MESON_TAC[JSM_MONT_BOUND]);;

let JSM_MONT_DISCH_TAC =
  W(fun (asl,w) ->
    let bnd x =
      try snd(find (fun (_,th) -> concl th = mk_binop `(<=):num->num->bool` x `p_256`) asl)
      with Failure _ ->
        MATCH_MP LT_IMP_LE
         (snd(find (fun (_,th) -> concl th = mk_binop `(<):num->num->bool` x `p_256`) asl)) in
    let disch th =
      let c = concl th in
      if not(is_imp c) then th else
      let ant = lhand c in
      try (match term_match [] `x * y <= 2 EXP 256 * p_256` ant with
             _ -> let x = lhand(lhand ant) and y = rand(lhand ant) in
                  MP th (MATCH_MP JSM_MONT_BOUND (CONJ (bnd x) (bnd y))))
      with Failure _ ->
      try (match term_match [] `x EXP 2 <= 2 EXP 256 * p_256` ant with
             _ -> let x = lhand(lhand ant) in
                  MP th (MATCH_MP JSM_MONT_BOUND_SQ (bnd x)))
      with Failure _ -> th in
    RULE_ASSUM_TAC disch);;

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
              let bnd = mk_comb(mk_comb(`(<=):num->num->bool`,x),`p_256`) in
              let bth = snd(find (fun (_,a) -> concl a = bnd) asl) in
              JSM_NODE_RULE op (TRANS (AP_TERM `(&):num->int` th)
                                  (MP (SPEC x JSM_NEG_INT) bth)) in
            ASSUME_TAC(GSYM nth) THEN
            MAP_EVERY ASSUME_TAC (JSM_RES_BOUNDS op th)
       else failwith "JSM_CALL_TAC: result")) (asl,w) in
  (X86_STEPS_TAC exec [n+1] THEN
   X86_SUBROUTINE_SIM_TAC (routines_mc,exec,off,submc,subth)
     (jsm_ilist op off) m THEN
   (if op = "mul" || op = "sqr" then JSM_MONT_DISCH_TAC else ALL_TAC) THEN
   ABBREV_RES_TAC) (asl,w);;

(* The node facts among the assumptions, for JSM_LET_MATCH. *)

let jsm_node_facts asl =
  filter (fun th ->
    let c = concl th in
    is_eq c && type_of(lhand c) = `:int` &&
    (match strip_comb(lhand c) with
       Const(n,_),_ -> String.length n > 9 && String.sub n 0 9 = "p256_jsm_"
     | _ -> false)) (map snd asl);;

let jsm_tuple_list tm =
  let rec dest tm = try let l,r = dest_pair tm in l::dest r with _ -> [tm] in
  dest tm;;

let jsm_ints = map (fun v -> mk_comb(`(&):num->int`,mk_var(v,`:num`)));;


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
 [Jsteps 31;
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
  Jsteps 2;
  Jcall("negsqr","dG");
  Jsteps 4;
  Jcall("dotsq","dL");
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
  Jsteps 3;
  Jcall("optneg","yo");
  Jsteps 14];;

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
(* are named and their node facts &v = p256_jsm_conj?? args added.          *)
(* ------------------------------------------------------------------------- *)

let jsm_conj_ilist =
  let rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                             r),`s:x86state`) in
  let mem r = subst [rd r,`a:int64`] `read(memory :> bytes(a,8 * 4)) s` in
  map rd [`RDI`;`RSI`;`RDX`;`RCX`;`R8`;`R9`;`R10`;`R11`] @
  map mem [`RDX`;`RCX`;`R8`;`R9`;`R10`;`R11`] @
  [`pc:num`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let JSM_CONJ_PROJ_RULE =
  let defs = [p256_jsm_conjxp; p256_jsm_conjnp; p256_jsm_conjxm; p256_jsm_conjnm] in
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
    is_eq t && (try fst(dest_const(fst(strip_comb(lhs t)))) = "p256_jsm_conj"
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
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC
  and mc = p256_montjscalarmul_routines_mc in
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

let jsm_conj_depth = 48 + 152 + 56;;

let p256_montjscalarmul_conj_goal = jsm_chain_subst jsm_conj_depth jsm_rel_conj
 `!op om pu pv pk pxc pxq pnq u v k xc xq nq pc.
     !stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (op,64); (om,64);
          (pu,32); (pv,32); (pk,32); (pxc,32); (pxq,32); (pnq,32)] /\
     ALL (nonoverlapping (op,64))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (om,64);
          (pu,32); (pv,32); (pk,32); (pxc,32); (pxq,32); (pnq,32)] /\
     ALL (nonoverlapping (om,64))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc);
          (pu,32); (pv,32); (pk,32); (pxc,32); (pxq,32); (pnq,32)] /\
     u < p_256 /\ v < p_256 /\ k < p_256 /\ xc < p_256 /\ xq < p_256 /\
     nq < p_256
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [op; om; pu; pv; pk; pxc] s /\
               read R10 s = pxq /\ read R11 s = pnq /\
               bignum_from_memory (pu,4) s = u /\
               bignum_from_memory (pv,4) s = v /\
               bignum_from_memory (pk,4) s = k /\
               bignum_from_memory (pxc,4) s = xc /\
               bignum_from_memory (pxq,4) s = xq /\
               bignum_from_memory (pnq,4) s = nq)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               p256_jsm_conj (&u) (&v) (&k) (&xc) (&xq) (&nq) =
               (&(bignum_from_memory (op,4) s),
                &(bignum_from_memory (word_add op (word 32),4) s),
                &(bignum_from_memory (om,4) s),
                &(bignum_from_memory (word_add om (word 32),4) s)) /\
               bignum_from_memory (op,4) s < p_256 /\
               bignum_from_memory (word_add op (word 32),4) s < p_256 /\
               bignum_from_memory (om,4) s < p_256 /\
               bignum_from_memory (word_add om (word 32),4) s < p_256)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(op,64); memory :> bytes(om,64);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

(* ------------------------------------------------------------------------- *)
(* dbltan and dbl: the state (X, N, Z, L, G) at rdi, in place (dbl writes    *)
(* only X, N, Z).                                                            *)
(* ------------------------------------------------------------------------- *)

let jsm_dbltan_depth = 8 + 64 + 144;;
let jsm_dbl_depth = 8 + 64 + 144;;

let jsm_dbl_goal tan =
  let post =
    if tan then
     "p256_jsm_dbltan (&x) (&n) (&z) (&l) (&g) =\n\
      (&(bignum_from_memory (st,4) s),\n\
       &(bignum_from_memory (word_add st (word 32),4) s),\n\
       &(bignum_from_memory (word_add st (word 64),4) s),\n\
       &(bignum_from_memory (word_add st (word 96),4) s),\n\
       &(bignum_from_memory (word_add st (word 128),4) s)) /\\\n\
      bignum_from_memory (st,4) s < p_256 /\\\n\
      bignum_from_memory (word_add st (word 32),4) s < p_256 /\\\n\
      bignum_from_memory (word_add st (word 64),4) s < p_256 /\\\n\
      bignum_from_memory (word_add st (word 96),4) s < p_256 /\\\n\
      bignum_from_memory (word_add st (word 128),4) s <= p_256"
    else
     "p256_jsm_dbl (&x) (&n) (&z) (&l) (&g) =\n\
      (&(bignum_from_memory (st,4) s),\n\
       &(bignum_from_memory (word_add st (word 32),4) s),\n\
       &(bignum_from_memory (word_add st (word 64),4) s)) /\\\n\
      bignum_from_memory (st,4) s < p_256 /\\\n\
      bignum_from_memory (word_add st (word 32),4) s < p_256 /\\\n\
      bignum_from_memory (word_add st (word 64),4) s < p_256" in
  jsm_chain_subst jsm_dbltan_depth
   (if tan then jsm_rel_dbltan else jsm_rel_dbl)
   (parse_term
   ("!st x n z l g pc stackpointer returnaddress.\n\
       ALL (nonoverlapping (word_sub stackpointer (word d),d8))\n\
           [(word pc,LENGTH p256_montjscalarmul_routines_mc); (st,160)] /\\\n\
       nonoverlapping (st,160) (word pc,LENGTH p256_montjscalarmul_routines_mc) /\\\n\
       x < p_256 /\\ n < p_256 /\\ z < p_256 /\\ l < p_256 /\\ g <= p_256\n\
       ==> ensures x86\n\
            (\\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\\\n\
                 read RIP s = word(pc + off) /\\\n\
                 read RSP s = stackpointer /\\\n\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\\\n\
                 C_ARGUMENTS [st] s /\\\n\
                 bignum_from_memory (st,4) s = x /\\\n\
                 bignum_from_memory (word_add st (word 32),4) s = n /\\\n\
                 bignum_from_memory (word_add st (word 64),4) s = z /\\\n\
                 bignum_from_memory (word_add st (word 96),4) s = l /\\\n\
                 bignum_from_memory (word_add st (word 128),4) s = g)\n\
            (\\s. read RIP s = returnaddress /\\\n\
                 read RSP s = word_add stackpointer (word 8) /\\\n\
                 " ^ post ^ ")\n\
            (MAYCHANGE [RSP] ,,\n\
             MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,\n\
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,\n\
             MAYCHANGE [memory :> bytes(st,160);\n\
                        memory :> bytes(word_sub stackpointer (word d),d)])"));;

let p256_montjscalarmul_dbltan_goal = jsm_dbl_goal true;;
let p256_montjscalarmul_dbl_goal = jsm_dbl_goal false;;

(* ------------------------------------------------------------------------- *)
(* madd: the state at rdi (X, N, Z in, the state X, N, Z, L, G out), the     *)
(* entry x at rsi and its 2y at rdx.                                         *)
(* ------------------------------------------------------------------------- *)

let jsm_madd_depth = 24 + 224 + 144;;

let p256_montjscalarmul_madd_goal = jsm_chain_subst jsm_madd_depth jsm_rel_madd
 `!st pxe pne x n z xe ne pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (st,160);
          (pxe,32); (pne,32)] /\
     ALL (nonoverlapping (st,160))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (pxe,32); (pne,32)] /\
     x < p_256 /\ n < p_256 /\ z < p_256 /\ xe < p_256 /\ ne < p_256
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; pxe; pne] s /\
               bignum_from_memory (st,4) s = x /\
               bignum_from_memory (word_add st (word 32),4) s = n /\
               bignum_from_memory (word_add st (word 64),4) s = z /\
               bignum_from_memory (pxe,4) s = xe /\
               bignum_from_memory (pne,4) s = ne)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               p256_jsm_madd (&x) (&n) (&z) (&xe) (&ne) =
               (&(bignum_from_memory (st,4) s),
                &(bignum_from_memory (word_add st (word 32),4) s),
                &(bignum_from_memory (word_add st (word 64),4) s),
                &(bignum_from_memory (word_add st (word 96),4) s),
                &(bignum_from_memory (word_add st (word 128),4) s)) /\
               bignum_from_memory (st,4) s < p_256 /\
               bignum_from_memory (word_add st (word 32),4) s < p_256 /\
               bignum_from_memory (word_add st (word 64),4) s < p_256 /\
               bignum_from_memory (word_add st (word 96),4) s < p_256 /\
               bignum_from_memory (word_add st (word 128),4) s <= p_256)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,160);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

(* ------------------------------------------------------------------------- *)
(* The proofs.                                                               *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMUL_CONJ = time prove
 (p256_montjscalarmul_conj_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`op:int64`; `om:int64`; `pu:int64`; `pv:int64`; `pk:int64`; `pxc:int64`;
    `pxq:int64`; `pnq:int64`; `u:num`; `v:num`; `k:num`; `xc:num`; `xq:num`;
    `nq:num`; `pc:num`]
   jsm_conj_depth jsm_acts_conj
   (JSM_CHAIN_FINAL_TAC p256_jsm_conj ["u";"v";"k";"xc";"xq";"nq"]));;

jsm_conj_thm := P256_MONTJSCALARMUL_CONJ;;

let P256_MONTJSCALARMUL_DBLTAN = time prove
 (p256_montjscalarmul_dbltan_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `x:num`; `n:num`; `z:num`; `l:num`; `g:num`; `pc:num`]
   jsm_dbltan_depth jsm_acts_dbltan
   (JSM_CHAIN_FINAL_TAC p256_jsm_dbltan ["x";"n";"z";"l";"g"]));;

let P256_MONTJSCALARMUL_DBL = time prove
 (p256_montjscalarmul_dbl_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `x:num`; `n:num`; `z:num`; `l:num`; `g:num`; `pc:num`]
   jsm_dbl_depth jsm_acts_dbl
   (JSM_CHAIN_FINAL_TAC p256_jsm_dbl ["x";"n";"z";"l";"g"]));;

let P256_MONTJSCALARMUL_MADD = time prove
 (p256_montjscalarmul_madd_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `pxe:int64`; `pne:int64`; `x:num`; `n:num`; `z:num`;
    `xe:num`; `ne:num`; `pc:num`]
   jsm_madd_depth jsm_acts_madd
   (JSM_CHAIN_FINAL_TAC p256_jsm_madd ["x";"n";"z";"xe";"ne"]));;

(* The value of a 4-word read at the current state, from the stores (and the
   digitized inputs) among the assumptions: |- read(bytes(a,32)) s_n = v. *)

let JSM_MEMVAL_TAC a v =
  W(fun (asl,w) ->
    let n = jsm_state_num (asl,w) in
    let sv = mk_var("s"^string_of_int n,`:x86state`) in
    let tm = mk_eq(subst [a,`a:int64`; sv,`s:x86state`]
                     `read (memory :> bytes (a,8 * 4)) s`,v) in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* start: rdi = the state, rsi = the entry (x, then 2y at + 32), rdx = F.    *)
(* The state becomes (x, 2y, 1, L, G) with (L, G) = p256_jsm_start x 2y F.   *)
(* ------------------------------------------------------------------------- *)

let jsm_start_depth = 24 + 128 + 56;;

let p256_montjscalarmul_start_goal = jsm_chain_subst jsm_start_depth jsm_rel_start
 `!st pe pf xe ne f pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (st,160); (pe,64);
          (pf,32)] /\
     ALL (nonoverlapping (st,160))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (pe,64); (pf,32)] /\
     xe < p_256 /\ ne < p_256 /\ f < p_256
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; pe; pf] s /\
               bignum_from_memory (pe,4) s = xe /\
               bignum_from_memory (word_add pe (word 32),4) s = ne /\
               bignum_from_memory (pf,4) s = f)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               bignum_from_memory (st,4) s = xe /\
               bignum_from_memory (word_add st (word 32),4) s = ne /\
               bignum_from_memory (word_add st (word 64),4) s =
               26959946660873538059280334323183841250350249843923952699046031785985 /\
               p256_jsm_start (&xe) (&ne) (&f) =
               (&(bignum_from_memory (word_add st (word 96),4) s),
                &(bignum_from_memory (word_add st (word 128),4) s)) /\
               bignum_from_memory (word_add st (word 96),4) s < p_256 /\
               bignum_from_memory (word_add st (word 128),4) s <= p_256)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,160);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let P256_MONTJSCALARMUL_START = time prove
 (p256_montjscalarmul_start_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `pe:int64`; `pf:int64`; `xe:num`; `ne:num`; `f:num`;
    `pc:num`]
   jsm_start_depth
   (Jtac(BIGNUM_DIGITIZE_TAC "xe_" `read (memory :> bytes (pe,8 * 4)) s0` THEN
         BIGNUM_DIGITIZE_TAC "ne_"
          `read (memory :> bytes (word_add pe (word 32),8 * 4)) s0`) ::
    (match jsm_acts_start with
       Jsteps k :: rest ->
         Jsteps k ::
         Jtac(JSM_MEMVAL_TAC `st:int64` `xe:num` THEN
              JSM_MEMVAL_TAC `word_add st (word 32):int64` `ne:num` THEN
              JSM_MEMVAL_TAC `word_add st (word 64):int64`
               `26959946660873538059280334323183841250350249843923952699046031785985`) :: rest
     | _ -> failwith "start actions"))
   (JSM_CHAIN_FINAL_TAC p256_jsm_start ["xe";"ne";"f"]));;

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

let jsm_end_depth = 32 + 40 + 48;;

let p256_montjscalarmul_end_goal = jsm_chain_subst jsm_end_depth jsm_rel_end
 `!res st pf negm x n z f pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (res,96); (st,160);
          (pf,32)] /\
     ALL (nonoverlapping (res,96))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (st,160); (pf,32)] /\
     n < p_256 /\ z < p_256 /\ f < p_256
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [res; st; pf; negm] s /\
               bignum_from_memory (st,4) s = x /\
               bignum_from_memory (word_add st (word 32),4) s = n /\
               bignum_from_memory (word_add st (word 64),4) s = z /\
               bignum_from_memory (pf,4) s = f)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               bignum_from_memory (res,4) s = x /\
               &(bignum_from_memory (word_add res (word 32),4) s) =
               (if negm = word 0
                then p256_jsm_half (&n)
                else p256_jsm_neg (p256_jsm_half (&n))) /\
               &(bignum_from_memory (word_add res (word 64),4) s) =
               p256_jsm_mul (&z) (&f) /\
               bignum_from_memory (word_add res (word 32),4) s < p_256 /\
               bignum_from_memory (word_add res (word 64),4) s < p_256)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let JSM_WORD_NOT_EQ_0 = prove
 (`!w:int64. word_not w = word 0 <=> w = word 18446744073709551615`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `word_not:int64->int64`) THEN
    REWRITE_TAC[WORD_NOT_NOT] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC WORD_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV]);;

let P256_MONTJSCALARMUL_END = time prove
 (p256_montjscalarmul_end_goal,
  JSM_CHAIN_ROUTINE_TAC
   [`res:int64`; `st:int64`; `pf:int64`; `negm:int64`; `x:num`; `n:num`;
    `z:num`; `f:num`; `pc:num`]
   jsm_end_depth
   (Jtac(BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (st,8 * 4)) s0`) ::
    map (fun a -> match a with
                    Jcall("optneg",_) ->
                      Jtac(JSM_RAWCALL_TAC P256_MONTJSCALARMUL_ROUTINES_EXEC
                             p256_montjscalarmul_routines_mc "optneg")
                  | _ -> a) jsm_acts_end @
    [Jtac(JSM_MEMVAL_TAC `res:int64` `x:num`)])
   (COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_jsm_neg] THEN
    ASM_SIMP_TAC[LT_IMP_LE; GSYM JSM_NEG_INT; JSM_MOD_P256_LT]));;

(* ------------------------------------------------------------------------- *)
(* window: rdi = the state, rsi = the entry (x, 2y), rdx = 0 or -1: five     *)
(* dbltan, dbl, the entry's 2y negated by optneg if rdx = -1, madd.          *)
(* ------------------------------------------------------------------------- *)





let JSM_OPTNEG_INT = prove
 (`!b ne. ne < p_256
          ==> &(if ~(word_neg(word(bitval b)):int64 = word 0)
                then (p_256 - ne) MOD p_256 else ne) =
              (if b then p256_jsm_neg (&ne) else &ne)`,
  REPEAT STRIP_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[p256_jsm_neg] THEN
  ASM_SIMP_TAC[LT_IMP_LE; GSYM JSM_NEG_INT]);;

(* A call of a routine of the blob whose result is a tuple equation
   f args = (&(read ...), ...): the components are named. *)

let jsm_mem k =
  if k = 0 then `read (memory :> bytes (read RDI s,8 * 4)) s`
  else subst [mk_small_numeral k,`k:num`]
        `read (memory :> bytes (word_add (read RDI s) (word k),8 * 4)) s`;;

let jsm_tail = [`pc:num`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let jsm_state_ilist = [`read RDI s`] @ map jsm_mem [0;32;64;96;128] @ jsm_tail;;

let jsm_madd_ilist =
  [`read RDI s`; `read RSI s`; `read RDX s`] @ map jsm_mem [0;32;64] @
  [`read (memory :> bytes (read RSI s,8 * 4)) s`;
   `read (memory :> bytes (read RDX s,8 * 4)) s`] @ jsm_tail;;

let JSM_BLOBCALL_TAC fname th ilist names (asl,w) =
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC
  and mc = p256_montjscalarmul_routines_mc in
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

let jsm_window_depth = 24 + 32 + 400;;

let p256_montjscalarmul_window_goal = jsm_chain_subst jsm_window_depth jsm_rel_window
 `!st pe b x n z l g xe ne pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (st,160); (pe,64)] /\
     ALL (nonoverlapping (st,160))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (pe,64)] /\
     x < p_256 /\ n < p_256 /\ z < p_256 /\ l < p_256 /\ g <= p_256 /\
     xe < p_256 /\ ne < p_256
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; pe; word_neg(word(bitval b))] s /\
               bignum_from_memory (st,4) s = x /\
               bignum_from_memory (word_add st (word 32),4) s = n /\
               bignum_from_memory (word_add st (word 64),4) s = z /\
               bignum_from_memory (word_add st (word 96),4) s = l /\
               bignum_from_memory (word_add st (word 128),4) s = g /\
               bignum_from_memory (pe,4) s = xe /\
               bignum_from_memory (word_add pe (word 32),4) s = ne)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               p256_jsm_window (&x,&n,&z,&l,&g)
                 (&xe,if b then p256_jsm_neg (&ne) else &ne) =
               (&(bignum_from_memory (st,4) s),
                &(bignum_from_memory (word_add st (word 32),4) s),
                &(bignum_from_memory (word_add st (word 64),4) s),
                &(bignum_from_memory (word_add st (word 96),4) s),
                &(bignum_from_memory (word_add st (word 128),4) s)) /\
               bignum_from_memory (st,4) s < p_256 /\
               bignum_from_memory (word_add st (word 32),4) s < p_256 /\
               bignum_from_memory (word_add st (word 64),4) s < p_256 /\
               bignum_from_memory (word_add st (word 96),4) s < p_256 /\
               bignum_from_memory (word_add st (word 128),4) s <= p_256)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,160);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let P256_MONTJSCALARMUL_WINDOW = time prove
 (p256_montjscalarmul_window_goal,
  let dbltan k =
    let nm s = s ^ string_of_int k in
    Jtac(JSM_BLOBCALL_TAC "p256_jsm_dbltan" P256_MONTJSCALARMUL_DBLTAN
           jsm_state_ilist (map nm ["x";"n";"z";"l";"g"])) in
  let acts =
    [Jsteps 8; dbltan 1; Jsteps 1; dbltan 2; Jsteps 1; dbltan 3; Jsteps 1;
     dbltan 4; Jsteps 1; dbltan 5; Jsteps 1;
     Jtac(JSM_BLOBCALL_TAC "p256_jsm_dbl" P256_MONTJSCALARMUL_DBL
            jsm_state_ilist ["x6";"n6";"z6"]);
     Jsteps 3;
     Jtac(JSM_RAWCALL_TAC P256_MONTJSCALARMUL_ROUTINES_EXEC
            p256_montjscalarmul_routines_mc "optneg");
     Jtac(SUBGOAL_THEN
           `(if ~(word_neg (word (bitval b)):int64 = word 0)
             then (p_256 - ne) MOD p_256 else ne) < p_256`
          ASSUME_TAC THENL
           [COND_CASES_TAC THEN ASM_REWRITE_TAC[JSM_MOD_P256_LT]; ALL_TAC]);
     Jsteps 3;
     Jtac(JSM_BLOBCALL_TAC "p256_jsm_madd" P256_MONTJSCALARMUL_MADD
            jsm_madd_ilist ["xo";"no";"zo";"lo";"go"]);
     Jsteps 5] in
  JSM_CHAIN_ROUTINE_TAC
   [`st:int64`; `pe:int64`; `b:bool`; `x:num`; `n:num`; `z:num`; `l:num`;
    `g:num`; `xe:num`; `ne:num`; `pc:num`]
   jsm_window_depth acts
   (ASM_SIMP_TAC[GSYM JSM_OPTNEG_INT] THEN
    REWRITE_TAC[p256_jsm_window; p256_jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_jsm_dbltan_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_jsm_dbl_t] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_jsm_madd_t] THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The routines with loops: windows (the windows of one batch).              *)
(* ------------------------------------------------------------------------- *)




(* The entry of window j of a batch with its sign: negated iff its digit byte
   is >= 128. *)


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

let jsm_windows_depth = 40 + 464;;

let p256_montjscalarmul_windows_goal = jsm_chain_subst jsm_windows_depth jsm_rel_windows
 `!st pa pd k x n z l g E D pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (st,160); (pa,2048);
          (pd,32)] /\
     ALL (nonoverlapping (st,160))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (pa,2048); (pd,32)] /\
     0 < k /\ k <= 32 /\
     x < p_256 /\ n < p_256 /\ z < p_256 /\ l < p_256 /\ g <= p_256 /\
     (!j. j < k ==> p256_jsm_ent_x E j < p_256 /\ p256_jsm_ent_n E j < p_256)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; pa; pd; word k] s /\
               bignum_from_memory (st,4) s = x /\
               bignum_from_memory (word_add st (word 32),4) s = n /\
               bignum_from_memory (word_add st (word 64),4) s = z /\
               bignum_from_memory (word_add st (word 96),4) s = l /\
               bignum_from_memory (word_add st (word 128),4) s = g /\
               read (memory :> bytes(pa,2048)) s = E /\
               read (memory :> bytes(pd,32)) s = D)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               p256_jsm_wst (&x,&n,&z,&l,&g) E D k k =
               (&(bignum_from_memory (st,4) s),
                &(bignum_from_memory (word_add st (word 32),4) s),
                &(bignum_from_memory (word_add st (word 64),4) s),
                &(bignum_from_memory (word_add st (word 96),4) s),
                &(bignum_from_memory (word_add st (word 128),4) s)) /\
               bignum_from_memory (st,4) s < p_256 /\
               bignum_from_memory (word_add st (word 32),4) s < p_256 /\
               bignum_from_memory (word_add st (word 64),4) s < p_256 /\
               bignum_from_memory (word_add st (word 96),4) s < p_256 /\
               bignum_from_memory (word_add st (word 128),4) s <= p_256)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,160);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let jsm_windows_inv =
 `\i s. (read RSP s = word_add stackpointer (word 464) /\
         read (memory :> bytes64 (word_add stackpointer (word 504))) s =
         returnaddress /\
         read (memory :> bytes64 (word_add stackpointer (word 496))) s = init_RBX /\
         read (memory :> bytes64 (word_add stackpointer (word 488))) s = init_RBP /\
         read (memory :> bytes64 (word_add stackpointer (word 480))) s = init_R12 /\
         read (memory :> bytes64 (word_add stackpointer (word 472))) s = init_R13 /\
         read R14 s = init_R14 /\ read R15 s = init_R15 /\
         read RBX s = st /\ read RBP s = pa /\ read R12 s = pd /\
         read R13 s = word(k - i) /\
         read (memory :> bytes(pa,2048)) s = E /\
         read (memory :> bytes(pd,32)) s = D /\
         p256_jsm_wst (&x,&n,&z,&l,&g) E D k i =
         (&(read (memory :> bytes (st,8 * 4)) s),
          &(read (memory :> bytes (word_add st (word 32),8 * 4)) s),
          &(read (memory :> bytes (word_add st (word 64),8 * 4)) s),
          &(read (memory :> bytes (word_add st (word 96),8 * 4)) s),
          &(read (memory :> bytes (word_add st (word 128),8 * 4)) s)) /\
         read (memory :> bytes (st,8 * 4)) s < p_256 /\
         read (memory :> bytes (word_add st (word 32),8 * 4)) s < p_256 /\
         read (memory :> bytes (word_add st (word 64),8 * 4)) s < p_256 /\
         read (memory :> bytes (word_add st (word 96),8 * 4)) s < p_256 /\
         read (memory :> bytes (word_add st (word 128),8 * 4)) s <= p_256) /\
        (read ZF s <=> i = k)`;;

let JSM_WORD_SUB1 = prove
 (`!m. 1 <= m ==> word_sub (word m) (word 1):int64 = word(m - 1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[WORD_SUB]);;

let JSM_WIN_ADDR = prove
 (`!j (pa:int64). word_add (word_shl (word j) 6) pa = word_add pa (word (64 * j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_SHL_WORD; ARITH_RULE `2 EXP 6 * j = 64 * j`] THEN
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

let JSM_WIN_MASK_TAC dt (asl,w) =
  let th = snd(find (fun (_,th) -> let c = concl th in
     is_eq c && is_comb(lhs c) && rator(lhs c) = `read RDX`) asl) in
  let t = rhs(concl th) in
  let v = `v:byte` in
  let t' = subst [v,dt] t in
  let goal = list_mk_forall([v],
    mk_eq(t',`word_neg(word(bitval(bit 7 (v:byte)))):int64`)) in
  let lem = prove(goal, GEN_TAC THEN AP_TERM_TAC THEN BITBLAST_TAC) in
  (RULE_ASSUM_TAC(REWRITE_RULE[SPECL [dt] lem])) (asl,w);;

(* Name the state reads at s0 (so that the simulation carries them). *)

let JSM_ABBREV_STATE_TAC =
  MAP_EVERY (fun (v,k) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      if k = 0 then `read (memory :> bytes (st,8 * 4)) s0`
      else subst [mk_small_numeral k,`k:num`]
        `read (memory :> bytes (word_add st (word k),8 * 4)) s0`)))
   [("x0",0); ("n0",32); ("z0",64); ("l0",96); ("g0",128)];;

let jsm_window_ilist =
  [`read RDI s`; `read RSI s`;
   `128 <= p256_jsm_byte D (k - 1 - i)`] @
  map jsm_mem [0;32;64;96;128] @
  [`read (memory :> bytes (read RSI s,8 * 4)) s`;
   `read (memory :> bytes (word_add (read RSI s) (word 32),8 * 4)) s`] @
  jsm_tail;;

let P256_MONTJSCALARMUL_WINDOWS = time prove
 (p256_montjscalarmul_windows_goal,
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC
  and mc = p256_montjscalarmul_routines_mc in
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
    REWRITE_TAC[p256_jsm_wst; SUB_0];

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
                  word (p256_jsm_byte D (k - 1 - i))` ASSUME_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `(k - 1 - i) MOD 2 EXP 64 = k - 1 - i` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[p256_jsm_byte] THEN MATCH_MP_TAC JSM_READ_BYTES8_SUB THEN
      EXISTS_TAC `32` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec (2--9) THEN
    JSM_WIN_MASK_TAC `word (p256_jsm_byte D (k - 1 - i)):byte` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP JSM_BIT7_BYTE
      (SPECL [`D:num`; `k - 1 - i`] JSM_BYTE_LT)]) THEN
    SUBGOAL_THEN `k - 1 - i < 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[JSM_WIN_ADDR]) THEN
    SUBGOAL_THEN
     `read (memory :> bytes (word_add pa (word (64 * (k - 1 - i))),8 * 4)) s9 =
      p256_jsm_ent_x E (k - 1 - i) /\
      read (memory :> bytes (word_add (word_add pa (word (64 * (k - 1 - i))))
                                      (word 32),8 * 4)) s9 =
      p256_jsm_ent_n E (k - 1 - i)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`pa:int64`; `64 * (k - 1 - i)`; `8 * 4`; `2048`; `E:num`;
                      `s9:x86state`] JSM_READ_BYTES_SUB);
        MP_TAC(SPECL [`pa:int64`; `64 * (k - 1 - i) + 32`; `8 * 4`; `2048`;
                      `E:num`; `s9:x86state`] JSM_READ_BYTES_SUB)] THEN
      ASM_REWRITE_TAC[] THEN
      (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
      REWRITE_TAC[p256_jsm_ent_x; p256_jsm_ent_n; ARITH_RULE `8 * 8 * 4 = 256`;
                  ARITH_RULE `8 * (64 * j) = 512 * j`;
                  ARITH_RULE `8 * (64 * j + 32) = 512 * j + 256`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes (word_add pa (word (64 * (k - 1 - i) + 32)),8 * 4)) s9 =
      p256_jsm_ent_n E (k - 1 - i)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]; ALL_TAC] THEN
    SUBGOAL_THEN `p256_jsm_ent_x E (k - 1 - i) < p_256 /\
                  p256_jsm_ent_n E (k - 1 - i) < p_256` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec [10] THEN
    X86_SUBROUTINE_SIM_TAC (mc,exec,0,mc,P256_MONTJSCALARMUL_WINDOW)
      jsm_window_ilist 11 THEN
    X86_STEPS_TAC exec [12] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ADD1; p256_jsm_wst] THEN ASM_REWRITE_TAC[p256_jsm_wentry] THEN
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



(* ------------------------------------------------------------------------- *)
(* digits: rdi = output (43 bytes), rsi = u (5 words): byte j is             *)
(* p256_jsm_digit_byte j (bits 6 j .. 6 j + 5 of u).                         *)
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

(* The five words of u from the 40 bytes at pu (state sv). *)

let JSM_BLOAD_TAC sv =
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         subst [sv,`s:x86state`] `read (memory :> bytes(pu,8 * 5)) s`
      then
        MP_TAC(MATCH_MP JSM_READ_BYTES64_SUB
           (CONJ th (ARITH_RULE(subst [mk_small_numeral k,`k:num`]
                                       `k + 8 <= 8 * 5`))))
      else NO_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; DIV_1; EXP; JSM_WORD64_MOD] THEN DISCH_TAC)
   [0;8;16;24;32];;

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

let p256_montjscalarmul_digits_goal =
 rhs(concl(GEN_REWRITE_CONV DEPTH_CONV [ADD_0]
 (jsm_chain_subst jsm_digits_depth jsm_rel_digits
 `!out pu u pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (out,43); (pu,40)] /\
     ALL (nonoverlapping (out,43))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (pu,40)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; pu] s /\
               bignum_from_memory (pu,5) s = u)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(out,43)) s = p256_jsm_dpre u 43)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,43);
                      memory :> bytes(word_sub stackpointer (word d),d)])`)));;

let jsm_digits_inv =
 `\i s. (u < 2 EXP 320 /\ read RSP s = stackpointer /\
         read (memory :> bytes64 (word_add stackpointer (word 16))) s =
         returnaddress /\
         read (memory :> bytes64 (word_add stackpointer (word 8))) s = init_RBX /\
         read (memory :> bytes64 stackpointer) s = init_R12 /\
         read RBP s = init_RBP /\ read R13 s = init_R13 /\
         read R14 s = init_R14 /\ read R15 s = init_R15 /\
         read RDI s = out /\ read RSI s = word i /\
         read R12 s = word(if EVEN i then 128 else 0) /\
         read R8 s = word(u DIV 2 EXP (0 + 6 * i)) /\
         read R9 s = word(u DIV 2 EXP (64 + 6 * i)) /\
         read R10 s = word(u DIV 2 EXP (128 + 6 * i)) /\
         read R11 s = word(u DIV 2 EXP (192 + 6 * i)) /\
         read RBX s = word(u DIV 2 EXP (256 + 6 * i)) /\
         read (memory :> bytes(out,i)) s = p256_jsm_dpre u i) /\
        (read ZF s <=> i = 43)`;;

let JSM_BYTE_MOD = REWRITE_RULE[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 256`]
  (INST_TYPE [`:8`,`:N`] WORD_MOD_SIZE);;

(* The stored digit byte (a term in the word wt of the low bits and the
   parity word of R12, word 128 or word 0 for e = T or F) as
   word(p256_jsm_digit_byte i (val wt MOD 64)) when EVEN i <=> e: by
   bit-blasting the dependence on the low 6 bits only, and the 64 cases. *)

let JSM_DIGIT_BYTE_TAC e wt (asl,w) =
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
  let db = subst [e,`e:bool`]
    `\h. (if h < 32 then 31 - h else h - 32) + (if ~((h < 32) <=> e) then 128 else 0)` in
  let enum = prove(mk_forall(hv, mk_imp(`h < 64`, mk_eq(th_h, mk_comb(`word:num->byte`,
                                                         mk_comb(db,hv))))),
                   CONV_TAC EXPAND_CASES_CONV THEN
                   CONV_TAC(DEPTH_CONV BETA_CONV) THEN
                   CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
                   CONV_TAC WORD_REDUCE_CONV) in
  let res = prove(mk_forall(wv, mk_eq(tw, mk_comb(`word:num->byte`,
                     mk_comb(db,`val(w:int64) MOD 64`)))),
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
  (RULE_ASSUM_TAC(REWRITE_RULE[SPEC wt res]) THEN
   RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BETA_CONV))) (asl,w);;

(* The parity word after xor r12d, 128. *)

let JSM_PARITY_STEP_TAC e =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhs c) && rator(lhs c) = `read R12` ||
       is_eq c && is_comb(lhs c) && is_comb(rator(lhs c)) &&
       rator(rator(lhs c)) = `read:(x86state,int64)component->x86state->int64` &&
       rand(rator(lhs c)) = `R12`
    then CONV_RULE(RAND_CONV(DEPTH_CONV WORD_RED_CONV THENC
                             DEPTH_CONV WORD_NUM_RED_CONV)) th
    else th);;

let JSM_MOD64_MOD = prove
 (`!x. (x MOD 2 EXP 64) MOD 64 = x MOD 64`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `64 = 2 EXP 6`; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let JSM_DIGIT_BODY_TAC e =
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
  X86_STEPS_TAC exec (1--13) THEN
  JSM_DIGIT_BYTE_TAC e `word (u DIV 2 EXP (0 + 6 * i)):int64` THEN
  X86_STEPS_TAC exec (14--21) THEN
  JSM_PARITY_STEP_TAC e THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES; ASSUME `val(word i:int64) = i`]) THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC WORD_RULE;
    ASM_REWRITE_TAC[EVEN_ADD; ARITH_EVEN] THEN CONV_TAC WORD_REDUCE_CONV;
    MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
    MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
    MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
    MATCH_MP_TAC JSM_SHRD6_LEMMA THEN ARITH_TAC;
    MATCH_MP_TAC JSM_USHR6_LEMMA THEN
    CONJ_TAC THENL [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 320` THEN
                    CONJ_TAC THENL
                     [FIRST_ASSUM ACCEPT_TAC;
                      REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
                      ARITH_TAC];
                    ARITH_TAC];
    REWRITE_TAC[JSM_DIGIT_STEP] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[READ_MEMORY_BYTES_BYTES8] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_64; ADD_CLAUSES; JSM_MOD64_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[p256_jsm_digit_byte] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`i:num`; `u DIV 2 EXP (6 * i)`] JSM_DIGIT_BYTE_LT) THEN
    REWRITE_TAC[p256_jsm_digit_byte] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    ASM_CASES_TAC `i = 42` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `(i + 18446744073709551574) MOD 18446744073709551616 =
                  i + 18446744073709551574` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]];;

let P256_MONTJSCALARMUL_DIGITS = time prove
 (p256_montjscalarmul_digits_goal,
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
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
  ENSURES_WHILE_PUP_TAC `43`
   (pcoff(jsm_rel_digits + jsm_loop_digits))
   (pcoff(jsm_rel_digits + jsm_jump_digits)) jsm_digits_inv THEN
  REWRITE_TAC[ARITH_RULE `~(43 = 0)`] THEN REPEAT CONJ_TAC THENL
   [(*** The loads of u ***)
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `u < 2 EXP 320` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `read (memory :> bytes (pu,8 * 5)) s0 = u`
        then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
      MP_TAC(ISPECL [`pu:int64`; `8 * 5`; `read memory s0`] READ_BYTES_BOUND) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    JSM_BLOAD_TAC `s0:x86state` THEN
    X86_STEPS_TAC exec (1--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_jsm_dpre; READ_MEMORY_BYTES_TRIVIAL; MULT_CLAUSES; ADD_CLAUSES;
                EXP; DIV_1; EVEN] THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** One digit ***)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ASM_CASES_TAC `EVEN i` THEN
    FIRST_ASSUM(fun cth ->
      if concl cth = `EVEN i` || concl cth = `~EVEN i` then
        RULE_ASSUM_TAC(fun th ->
          let c = concl th in
          if is_eq c && lhs c = `read R12 s0` then REWRITE_RULE[cth] th else th)
      else NO_TAC) THENL
     [JSM_DIGIT_BODY_TAC `T`; JSM_DIGIT_BODY_TAC `F`];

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
(* The byte planes of a table TA of 32 entries of 64 bytes: plane b (32      *)
(* bytes) is byte b of the entries 0..31; the selection of the entries with  *)
(* the indices of 32 digit bytes D (bits 0..4).                              *)
(* ------------------------------------------------------------------------- *)











(* ------------------------------------------------------------------------- *)
(* The lookups: the byte transpositions transposeP and transposeS (after     *)
(* C4A's transpose of p384_jscalarmulbase), selrows, select and planes.      *)
(* ------------------------------------------------------------------------- *)

let p256_jsm_j16 = new_definition
 `p256_jsm_j16 (f:num->byte) =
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

(* transposeP: rows r of two 16-byte halves at rsi + 64 r and rsi + 64 r +
   1024; column w (32 bytes) at rdi + 32 w: [bytes w of the low halves |
   bytes w of the high halves]. *)

let p256_montjscalarmul_transposeP_goal =
  let inputs = String.concat " /\\\n             "
   (flat(map (fun r ->
     ["read (memory :> bytes128 ("^jsm_addr "src" (64 * r)^")) s = lo"^string_of_int r;
      "read (memory :> bytes128 ("^jsm_addr "src" (64 * r + 1024)^")) s = hi"^string_of_int r])
     (0--15))) in
  let outputs = String.concat " /\\\n             "
   (map (fun w ->
     "read (memory :> bytes256 ("^jsm_addr "dst" (32 * w)^")) s =\n\
             (word_join (p256_jsm_j16 (\\r. word_subword (EL r "^jsm_list "hi"^":int128) ("^
             string_of_int(8 * w)^",8)))\n\
                        (p256_jsm_j16 (\\r. word_subword (EL r "^jsm_list "lo"^":int128) ("^
             string_of_int(8 * w)^",8))):int256)") (0--15)) in
  let chunks = String.concat "; "
   (map (fun w -> "memory :> bytes256 ("^jsm_addr "dst" (32 * w)^")") (0--15)) in
  parse_term(
  "!src dst "^String.concat " " (map (fun r -> "lo"^string_of_int r) (0--15))^" "^
  String.concat " " (map (fun r -> "hi"^string_of_int r) (0--15))^
  " pc stackpointer returnaddress.\n\
   ALL (nonoverlapping (word_sub stackpointer (word 520),528))\n\
       [(word pc,LENGTH p256_montjscalarmul_routines_mc); (src,2000); (dst,512)] /\\\n\
   ALL (nonoverlapping (dst,512))\n\
       [(word pc,LENGTH p256_montjscalarmul_routines_mc); (src,2000)]\n\
   ==> ensures x86\n\
        (\\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\\\n\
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
  REWRITE_TAC[fst P256_MONTJSCALARMUL_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_SIMD_STEPS_TAC P256_MONTJSCALARMUL_ROUTINES_EXEC (1--nsteps) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p256_jsm_j16] THEN
  CONV_TAC(TOP_DEPTH_CONV(BETA_CONV ORELSEC EL_CONV)) THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST;;

let P256_MONTJSCALARMUL_TRANSPOSEP = time prove
 (p256_montjscalarmul_transposeP_goal,
  JSM_TRANSPOSE_TAC jsm_rel_transposeP 216
   ([`src:int64`; `dst:int64`] @
    map (fun r -> mk_var("lo"^string_of_int r,`:int128`)) (0--15) @
    map (fun r -> mk_var("hi"^string_of_int r,`:int128`)) (0--15) @
    [`pc:num`]));;

(* transposeS: rows r of 32 bytes at rsi + 32 r; column c (c < 32, bytes c of
   the rows) at rdi + 64 (c MOD 16) + 1024 (c DIV 16). *)

let p256_montjscalarmul_transposeS_goal =
  let inputs = String.concat " /\\\n             "
   (map (fun r -> "read (memory :> bytes256 ("^jsm_addr "src" (32 * r)^")) s = row"^
                  string_of_int r) (0--15)) in
  let outputs = String.concat " /\\\n             "
   (flat(map (fun w -> map (fun h ->
     "read (memory :> bytes128 ("^jsm_addr "dst" (64 * w + 1024 * h)^")) s =\n\
             p256_jsm_j16 (\\r. word_subword (EL r "^jsm_list "row"^":int256) ("^
             string_of_int(128 * h + 8 * w)^",8))") [0;1]) (0--15))) in
  let chunks = String.concat "; "
   (flat(map (fun w -> map (fun h ->
     "memory :> bytes128 ("^jsm_addr "dst" (64 * w + 1024 * h)^")") [0;1]) (0--15))) in
  parse_term(
  "!src dst "^String.concat " " (map (fun r -> "row"^string_of_int r) (0--15))^
  " pc stackpointer returnaddress.\n\
   ALL (nonoverlapping (word_sub stackpointer (word 520),528))\n\
       [(word pc,LENGTH p256_montjscalarmul_routines_mc); (src,512); (dst,2000)] /\\\n\
   ALL (nonoverlapping (dst,2000))\n\
       [(word pc,LENGTH p256_montjscalarmul_routines_mc); (src,512)]\n\
   ==> ensures x86\n\
        (\\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\\\n\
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

let P256_MONTJSCALARMUL_TRANSPOSES = time prove
 (p256_montjscalarmul_transposeS_goal,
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

let p256_jsm_psel = new_definition
 `p256_jsm_psel (t:int128) (c:byte) =
    if bit 7 c then word 0
    else word_subword t (8 * val(word_subword c (0,4):4 word),8):byte`;;

let p256_jsm_sel1 = new_definition
 `p256_jsm_sel1 (P:int256) (c:int256) j =
    word_xor (p256_jsm_psel (word_subword P (0,128)) (word_subword c (8 * j,8)))
             (p256_jsm_psel (word_subword P (128,128)) (word_subword c (128 + 8 * j,8)))`;;

let p256_jsm_srow = new_definition
 `p256_jsm_srow (P:int256) (c8:int256) (c9:int256) =
    (word_join (p256_jsm_j16 (\j. p256_jsm_sel1 P c9 j)) (p256_jsm_j16 (\j. p256_jsm_sel1 P c8 j))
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

let p256_montjscalarmul_selrows_goal =
  let inputs = String.concat " /\\\n             "
   (map (fun r -> "read (memory :> bytes256 ("^jsm_addr "src" (32 * r)^")) s = pl"^
                  string_of_int r) (0--15)) in
  let outputs = String.concat " /\\\n             "
   (map (fun r -> "read (memory :> bytes256 ("^jsm_addr "dst" (32 * r)^")) s =\n\
             p256_jsm_srow pl"^string_of_int r^" c8 c9") (0--15)) in
  parse_term(
  "!src dst c8 c9 "^String.concat " " (map (fun r -> "pl"^string_of_int r) (0--15))^
  " pc stackpointer returnaddress.\n\
   nonoverlapping (stackpointer,8) (word pc,LENGTH p256_montjscalarmul_routines_mc) /\\\n\
   nonoverlapping (stackpointer,8) (src,512) /\\\n\
   nonoverlapping (stackpointer,8) (dst,512) /\\\n\
   ALL (nonoverlapping (dst,512))\n\
       [(word pc,LENGTH p256_montjscalarmul_routines_mc); (src,512)]\n\
   ==> ensures x86\n\
        (\\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\\\n\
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

let P256_MONTJSCALARMUL_SELROWS = time prove
 (p256_montjscalarmul_selrows_goal,
  MAP_EVERY X_GEN_TAC
   ([`src:int64`; `dst:int64`; `c8:int256`; `c9:int256`] @
    map (fun r -> mk_var("pl"^string_of_int r,`:int256`)) (0--15) @
    [`pc:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P256_MONTJSCALARMUL_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_SIMD_STEPS_TAC P256_MONTJSCALARMUL_ROUTINES_EXEC (1--113) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[p256_jsm_srow; p256_jsm_j16; p256_jsm_sel1; p256_jsm_psel] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  GEN_REWRITE_TAC I [JSM_WORD256_BYTES_LIST] THEN
  REPEAT CONJ_TAC THEN CONV_TAC(BINOP_CONV JSM_BYTE_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The byte planes (planes: four transposeP calls) and the lookups (select:  *)
(* the controls, then four selrows + transposeS calls).                      *)
(* ------------------------------------------------------------------------- *)

(* The 16-byte chunk at byte offset a of the table TA. *)

let p256_jsm_row = new_definition
 `p256_jsm_row TA a = word((TA DIV 2 EXP (8 * a)) MOD 2 EXP 128):int128`;;

(* The controls of selrows for the digit bytes 16 h .. 16 h + 15 of D. *)

let p256_jsm_cb = new_definition
 `p256_jsm_cb (x:byte) g = word_add (word_xor (word_and x (word 31)) (word g)) (word 112):byte`;;

let p256_jsm_ctrl = new_definition
 `p256_jsm_ctrl D h =
    (word_join (p256_jsm_j16 (\j. p256_jsm_cb (word(limb 8 D (16 * h + j))) 16))
               (p256_jsm_j16 (\j. p256_jsm_cb (word(limb 8 D (16 * h + j))) 0)):int256)`;;

let jsm_rows_list h =
  "[" ^ String.concat "; "
   (map (fun r -> "p256_jsm_row TA (16 * k + 64 * " ^ string_of_int r ^
                  (if h then " + 1024)" else ")")) (0--15)) ^ "]";;

let jsm_srows_list =
  "[" ^ String.concat "; "
   (map (fun r -> "p256_jsm_srow (word(p256_jsm_plane TA (16 * k + " ^ string_of_int r ^
                  "))) (p256_jsm_ctrl D 0) (p256_jsm_ctrl D 1)") (0--15)) ^ "]";;

(* ------------------------------------------------------------------------- *)
(* Bytes of words.                                                           *)
(* ------------------------------------------------------------------------- *)

let JSM_J16_BYTE = prove
 (`!f r. r < 16 ==> word_subword (p256_jsm_j16 f) (8 * r,8):byte = f r`,
  GEN_TAC THEN REWRITE_TAC[p256_jsm_j16] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let JSM_J16_EQ = prove
 (`!f g. (!r. r < 16 ==> f r = g r) ==> p256_jsm_j16 f = p256_jsm_j16 g`,
  REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[p256_jsm_j16]);;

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
            ==> word_subword (p256_jsm_row TA a) (8 * w,8):byte = word(limb 8 TA (a + w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_row; JSM_WORD_LIMB8] THEN
  AP_TERM_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_128; MOD_MOD_REFL] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`] THEN
  ASM_SIMP_TAC[JSM_LIMB8_SLICE]);;

let JSM_SUBWORD_PLANE = prove
 (`!TA b e. e < 32
            ==> word_subword (word(p256_jsm_plane TA b):int256) (8 * e,8):byte =
                word(limb 8 TA (64 * e + b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[JSM_WORD_LIMB8] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_256] THEN
  SIMP_TAC[MOD_LT; JSM_PLANE_BOUND] THEN ASM_SIMP_TAC[JSM_PLANE_LIMB]);;

(* ------------------------------------------------------------------------- *)
(* The selection of selrows with the controls of D.                          *)
(* ------------------------------------------------------------------------- *)

let JSM_SEL2 = prove
 (`!(P:int256) x.
     word_xor (p256_jsm_psel (word_subword P (0,128)) (p256_jsm_cb x 0))
              (p256_jsm_psel (word_subword P (128,128)) (p256_jsm_cb x 16)) =
     word_subword P (8 * val(word_and x (word 31):byte),8)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `?t. t < 32 /\ word_and x (word 31):byte = word t`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `val(word_and x (word 31):byte)` THEN REWRITE_TAC[WORD_VAL] THEN
    MP_TAC(ISPECL [`x:byte`; `5`] VAL_WORD_AND_MASK_WORD) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p256_jsm_cb; p256_jsm_psel; VAL_WORD; DIMINDEX_8] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `t < 32 ==> t < 2 EXP 8`] THEN
  UNDISCH_TAC `t < 32` THEN SPEC_TAC(`t:num`,`t:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_XOR_0] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let JSM_CTRL_BYTE = prove
 (`!D h j.
     j < 16
     ==> word_subword (p256_jsm_ctrl D h) (8 * j,8):byte =
         p256_jsm_cb (word(limb 8 D (16 * h + j))) 0 /\
         word_subword (p256_jsm_ctrl D h) (128 + 8 * j,8):byte =
         p256_jsm_cb (word(limb 8 D (16 * h + j))) 16`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_ctrl] THENL
   [MP_TAC(ISPECL
     [`p256_jsm_j16 (\j. p256_jsm_cb (word(limb 8 D (16 * h + j))) 16)`;
      `p256_jsm_j16 (\j. p256_jsm_cb (word(limb 8 D (16 * h + j))) 0)`; `j:num`]
     JSM_JOIN256_BYTE);
    MP_TAC(ISPECL
     [`p256_jsm_j16 (\j. p256_jsm_cb (word(limb 8 D (16 * h + j))) 16)`;
      `p256_jsm_j16 (\j. p256_jsm_cb (word(limb 8 D (16 * h + j))) 0)`; `j + 16`]
     JSM_JOIN256_BYTE)] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < 16 ==> j < 32 /\ j + 16 < 32 /\ ~(j + 16 < 16)`;
               ARITH_RULE `8 * (j + 16) = 128 + 8 * j`; ADD_SUB] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[JSM_J16_BYTE]);;

let JSM_SROW_BYTE = prove
 (`!(P:int256) D c.
     c < 32
     ==> word_subword (p256_jsm_srow P (p256_jsm_ctrl D 0) (p256_jsm_ctrl D 1)) (8 * c,8):byte =
         word_subword P (8 * p256_jsm_idx D c,8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_srow] THEN
  ASM_SIMP_TAC[JSM_JOIN256_BYTE] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[JSM_J16_BYTE; ARITH_RULE `~(c < 16) /\ c < 32 ==> c - 16 < 16`] THEN
  REWRITE_TAC[p256_jsm_sel1] THEN
  ASM_SIMP_TAC[JSM_CTRL_BYTE; ARITH_RULE `~(c < 16) /\ c < 32 ==> c - 16 < 16`] THEN
  REWRITE_TAC[JSM_SEL2; p256_jsm_idx] THEN
  REWRITE_TAC[ARITH_RULE `16 * 0 + c = c`] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(c < 16) ==> 16 * 1 + c - 16 = c`] THEN
  SIMP_TAC[JSM_VAL_WORD_AND_31; JSM_LIMB8_LT]);;

(* ------------------------------------------------------------------------- *)
(* The rows of the transpositions.                                           *)
(* ------------------------------------------------------------------------- *)

let JSM_EL_ROWS = prove
 (parse_term("!TA k e. e < 16 ==> EL e " ^ jsm_rows_list false ^
             " = p256_jsm_row TA (16 * k + 64 * e) /\\ EL e " ^ jsm_rows_list true ^
             " = p256_jsm_row TA (16 * k + 64 * e + 1024)"),
  GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let JSM_EL_SROWS = prove
 (parse_term("!TA D k e. e < 16 ==> EL e " ^ jsm_srows_list ^
             " = p256_jsm_srow (word(p256_jsm_plane TA (16 * k + e))) (p256_jsm_ctrl D 0) (p256_jsm_ctrl D 1)"),
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

(* Column w of transposeP for block k of the table: plane 16 k + w. *)

let JSM_TRANSPOSEP_PLANE = prove
 (parse_term("!TA k w p. w < 16 /\\ p = 8 * w ==>\n\
   (word_join (p256_jsm_j16 (\\r. word_subword (EL r " ^ jsm_rows_list true ^ ":int128) (p,8)))\n\
              (p256_jsm_j16 (\\r. word_subword (EL r " ^ jsm_rows_list false ^ ":int128) (p,8))):int256) =\n\
   word(p256_jsm_plane TA (16 * k + w))"),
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
   p256_jsm_j16 (\\r. word_subword (EL r " ^ jsm_srows_list ^ ":int256) (p,8)) =\n\
   p256_jsm_j16 (\\r. word(limb 8 TA (64 * p256_jsm_idx D c + 16 * k + r)))"),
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
     (!b. b < 64
          ==> read (memory :> bytes256 (word_add a (word (32 * b)))) s =
              word(p256_jsm_plane TA b))
     ==> read (memory :> bytes(a,2048)) s = p256_jsm_planes TA`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JSM_READ_BYTES_BYTEWISE THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p256_jsm_planes] THEN
    SUBST1_TAC(ARITH_RULE `8 * 2048 = 256 * 64`) THEN
    MATCH_MP_TAC JSM_DIGITSUM_BOUND THEN REWRITE_TAC[JSM_PLANE_BOUND];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i DIV 32`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`word_add a (word (32 * i DIV 32)):int64`; `s:x86state`;
                 `word(p256_jsm_plane TA (i DIV 32)):int256`; `i MOD 32`]
    JSM_READ_BYTES256_BYTES8) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `32 * i DIV 32 + i MOD 32 = i`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[JSM_WORD_LIMB8; VAL_WORD; DIMINDEX_256] THEN
  SIMP_TAC[MOD_LT; JSM_PLANE_BOUND] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM JSM_PLANES_LIMB; ARITH_RULE `i < 2048 ==> i DIV 32 < 64`] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`] THEN
  SIMP_TAC[JSM_LIMB8_LIMB; MOD_LT_EQ; ARITH_EQ] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

let JSM_READ_SELECTED = prove
 (`!(a:int64) s TA D.
     (!c k. c < 32 /\ k < 4
            ==> read (memory :> bytes128 (word_add a (word (64 * c + 16 * k)))) s =
                p256_jsm_j16 (\r. word(limb 8 TA (64 * p256_jsm_idx D c + 16 * k + r))))
     ==> read (memory :> bytes(a,2048)) s = p256_jsm_selected TA D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JSM_READ_BYTES_BYTEWISE THEN
  REWRITE_TAC[JSM_SELECTED_BOUND] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[JSM_SELECTED_LIMB] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i DIV 64`; `(i MOD 64) DIV 16`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`word_add a (word (64 * i DIV 64 + 16 * (i MOD 64) DIV 16)):int64`;
    `s:x86state`;
    `p256_jsm_j16 (\r. word(limb 8 TA (64 * p256_jsm_idx D (i DIV 64) +
                                  16 * (i MOD 64) DIV 16 + r)))`;
    `i MOD 16`] JSM_READ_BYTES128_BYTES8) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `i MOD 16 = (i MOD 64) MOD 16` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `64 = 16 * 4`; MOD_MOD]; ALL_TAC] THEN
  SUBGOAL_THEN `(64 * i DIV 64 + 16 * (i MOD 64) DIV 16) + (i MOD 64) MOD 16 = i`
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
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC
  and mc = p256_montjscalarmul_routines_mc in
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
(* planes: rdi = the planes (2048 bytes), rsi = the table TA.                *)
(* ------------------------------------------------------------------------- *)

let JSM_ROW_READ = prove
 (`!(a:int64) k s TA N.
     read (memory :> bytes(a,N)) s = TA /\ k + 16 <= N
     ==> read (memory :> bytes128 (word_add a (word k))) s = p256_jsm_row TA k`,
  REWRITE_TAC[p256_jsm_row] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC JSM_READ_BYTES128_SUB THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[]);;

(* The rows of block k at the current state, from the table's fact. *)

let JSM_ROWS_TAC k (asl,w) =
  let n = jsm_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = subst [sv,`s:x86state`]
    `read (memory :> bytes(tab,2048)) s = TA` in
  let th0 = snd(find (fun (_,th) -> concl th = pat) asl) in
  let fact (r,h) =
    let kt = parse_term("16 * " ^ string_of_int k ^ " + 64 * " ^ string_of_int r ^
                        (if h then " + 1024" else "")) in
    let side = ARITH_RULE(mk_binop `(<=):num->num->bool`
                 (mk_binop `(+):num->num->num` kt `16`) `2048`) in
    let th = MP (SPECL [`tab:int64`; kt; sv; `TA:num`; `2048`] JSM_ROW_READ)
                (CONJ th0 side) in
    CONV_RULE(LAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0])) th in
  MAP_EVERY (fun rh -> ASSUME_TAC(fact rh))
    (allpairs (fun h r -> (r,h)) [false;true] (0--15)) (asl,w);;

let jsm_transposeP_ilist k =
  let row r h =
    parse_term("p256_jsm_row TA (16 * " ^ string_of_int k ^ " + 64 * " ^ string_of_int r ^
               (if h then " + 1024)" else ")")) in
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

let p256_montjscalarmul_planes_goal = jsm_chain_subst jsm_planes_depth jsm_rel_planes
 `!pl tab TA pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (pl,2048); (tab,2048)] /\
     ALL (nonoverlapping (pl,2048))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (tab,2048)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [pl; tab] s /\
               read (memory :> bytes(tab,2048)) s = TA)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(pl,2048)) s = p256_jsm_planes TA)
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RSI; RDI] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pl,2048);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let JSM_PLANES_BLOCK_TAC k =
  JSM_ROWS_TAC k THEN
  JSM_NCALL_TAC P256_MONTJSCALARMUL_TRANSPOSEP (jsm_transposeP_ilist k) THEN
  JSM_DISCARD_TAC (fun t -> is_eq t && jsm_mentions "p256_jsm_row" (rhs t) &&
                            not(jsm_mentions "word_join" (rhs t))) THEN
  RULE_ASSUM_TAC(fun th -> try JSM_PLANE_FACT_RULE th with Failure _ -> th);;

let P256_MONTJSCALARMUL_PLANES = time prove
 (p256_montjscalarmul_planes_goal,
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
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
     read (memory :> bytes(a,2048)) s = p256_jsm_planes TA /\ b < 64
     ==> read (memory :> bytes256 (word_add a (word (32 * b)))) s =
         word(p256_jsm_plane TA b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `32 * b`; `2048`; `p256_jsm_planes TA`; `s:x86state`]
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
    `read (memory :> bytes(pl,2048)) s = p256_jsm_planes TA` in
  let th0 = snd(find (fun (_,th) -> concl th = pat) asl) in
  let fact r =
    let bt = parse_term("16 * " ^ string_of_int k ^ " + " ^ string_of_int r) in
    let side = ARITH_RULE(mk_binop `(<):num->num->bool` bt `64`) in
    let th = MP (SPECL [`pl:int64`; bt; sv; `TA:num`] JSM_PLANE_READ)
                (CONJ th0 side) in
    CONV_RULE(LAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0])) th in
  MAP_EVERY (fun r -> ASSUME_TAC(fact r)) (0--15) (asl,w);;

let jsm_selrows_ilist k =
  [`read RSI s`; `read RDI s`; `read YMM8 s`; `read YMM9 s`] @
  map (fun r -> parse_term("word(p256_jsm_plane TA (16 * " ^ string_of_int k ^ " + " ^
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
    Comb(Comb(Const("word_subword",_),Comb(Comb(Const("p256_jsm_row",_),x),a)),pr) ->
      let p,l = dest_pair pr in
      let n = dest_small_numeral p in
      if dest_small_numeral l <> 8 || n mod 8 <> 0 || n >= 128
      then failwith "JSM_ROW_BYTE_NUM_CONV" else
      let th = SPECL [x; a; mk_small_numeral(n / 8)] JSM_ROW_BYTE in
      let th' = MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))) in
      let th'' = CONV_RULE(LAND_CONV(RAND_CONV(LAND_CONV NUM_MULT_CONV))) th' in
      CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_REDUCE_CONV))) th''
  | _ -> failwith "JSM_ROW_BYTE_NUM_CONV";;

(* The controls computed by the prologue (YMM8, YMM9) as p256_jsm_ctrl D 0, 1. *)

let JSM_CTRL_TAC reg h (asl,w) =
  let n = jsm_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = mk_comb(mk_comb(`read:(x86state,int256)component->x86state->int256`,reg),sv) in
  let goal = mk_eq(rd,mk_comb(mk_comb(`p256_jsm_ctrl`,`D:num`),mk_small_numeral h)) in
  (SUBGOAL_THEN goal MP_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     GEN_REWRITE_TAC I [JSM_WORD256_BYTES_LIST] THEN
     REWRITE_TAC[p256_jsm_ctrl; p256_jsm_j16; p256_jsm_cb] THEN
     CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
     REPEAT CONJ_TAC THEN CONV_TAC(BINOP_CONV JSM_BYTE_CONV) THEN
     CONV_TAC(ONCE_DEPTH_CONV JSM_ROW_BYTE_NUM_CONV) THEN
     REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
     JSM_DISCARD_TAC (fun t -> is_eq t && lhs t = rd) THEN DISCH_TAC]) (asl,w);;

let JSM_SELECT_BLOCK_TAC k =
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
  JSM_STEPS_TAC exec 2 THEN
  JSM_PLANEREADS_TAC k THEN
  JSM_NCALL_TAC P256_MONTJSCALARMUL_SELROWS (jsm_selrows_ilist k) THEN
  JSM_DISCARD_TAC (fun t -> is_eq t && is_comb(rhs t) &&
                            jsm_mentions "p256_jsm_plane" (rhs t) &&
                            not(jsm_mentions "p256_jsm_srow" (rhs t))) THEN
  JSM_STEPS_TAC exec 2 THEN
  JSM_NCALL_TAC P256_MONTJSCALARMUL_TRANSPOSES jsm_transposeS_ilist THEN
  RULE_ASSUM_TAC(fun th ->
    if jsm_mentions "p256_jsm_j16" (concl th) && jsm_mentions "p256_jsm_srow" (concl th)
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

let p256_montjscalarmul_select_goal = jsm_chain_subst jsm_select_depth jsm_rel_select
 `!out pl pd TA D pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (out,2048); (pl,2048);
          (pd,32)] /\
     ALL (nonoverlapping (out,2048))
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (pl,2048); (pd,32)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; pl; pd] s /\
               read (memory :> bytes(pl,2048)) s = p256_jsm_planes TA /\
               read (memory :> bytes(pd,32)) s = D)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(out,2048)) s = p256_jsm_selected TA D)
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RSI; RDI] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,2048);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let P256_MONTJSCALARMUL_SELECT = time prove
 (p256_montjscalarmul_select_goal,
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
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
  JSM_STEPS_TAC exec 5 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC JSM_READ_SELECTED THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)

(* generated by gen/mktabacts.py: the records of the table program and the
   actions of the table interpreter *)

let jsm_tab_records =
 [(0,6,"10445521944578");
  (6,6,"10582962995202");
  (12,6,"10170644037634");
  (18,8,"675550252192759812");
  (26,6,"10857834610690");
  (32,8,"702572124836986881");
  (40,6,"10995277758473");
  (46,8,"666543052935921664");
  (54,6,"10582954606594");
  (60,8,"702571712520126465");
  (68,8,"702572537141264385");
  (76,8,"666543465256976385");
  (84,8,"702571712522223617");
  (92,8,"720586523333885952");
  (100,6,"11132716711938");
  (106,6,"10308089282562");
  (112,8,"693565063010713600");
  (120,8,"720586111025414145");
  (128,6,"10720393560066");
  (134,8,"693565475342254080");
  (142,8,"675550114749612033");
  (150,8,"675550527060180993");
  (158,8,"738600509532798977");
  (166,8,"702572262263357444");
  (174,8,"675550527079055361");
  (182,8,"738601334181199872");
  (190,8,"747607708793831424");
  (198,8,"756615732669710340");
  (206,8,"738601746489671681");
  (214,12,"2862782384641237212729442312");
  (226,6,"10170646134786");
  (232,8,"702572124836986880");
  (240,6,"11270168248322");
  (246,8,"720587347990675457");
  (254,8,"720587622864388097");
  (262,8,"720587347990675457");
  (270,10,"50175882481549275299847");
  (280,10,"50175864467700517437445");
  (290,6,"10995288244226");
  (296,8,"738601746500157440");
  (304,6,"10720412434434");
  (310,8,"765623344266477569");
  (318,8,"765623756577046529");
  (326,8,"702572262288523268");
  (334,8,"765623344268574721");
  (342,8,"783638155097014272");
  (350,6,"11270174539778");
  (356,8,"774631230707597316");
  (364,10,"51356474102266703380485");
  (374,6,"11270157762562");
  (380,8,"702572949485387776");
  (388,6,"12094814552066");
  (394,8,"720586111050579968");
  (402,8,"783638567397097473");
  (410,8,"783637330465390593");
  (418,8,"783638567397097473");
  (426,10,"47224457472951290167303");
  (436,6,"12369669390338");
  (442,8,"702571849982148608");
  (450,8,"702572124826501120");
  (458,8,"783637605318131712");
  (466,8,"819666814685413377");
  (474,8,"819666539809603585");
  (482,8,"675551351735844865");
  (490,8,"846689374528602112");
  (498,8,"693567124639055872");
  (506,8,"864704185359138816");
  (514,8,"873711659493883908");
  (522,8,"702573911579033600");
  (530,6,"13469181018114");
  (536,8,"873709872789585920");
  (544,8,"702575011063398400");
  (552,8,"702574049024278528");
  (560,8,"756618344045477888");
  (568,8,"702573224392654848");
  (576,8,"864704047895019520");
  (584,18,"990918868079788826636529905182193416667139");
  (602,8,"873708498370691072");
  (610,6,"11682466234374");
  (616,8,"702571849969565696");
  (624,8,"756614908038086656");
  (632,8,"702572949479096320");
  (640,8,"855694512163389440");
  (648,8,"864703773000335360");
  (656,6,"11270168248326");
  (662,18,"990918868036688435429386484833047474601987");
  (680,18,"816691803870675806718493368263192673779715");
  (698,8,"855696711178256384");
  (706,6,"11957350432770");
  (712,8,"666542915496968196");
  (720,8,"693566574837104640");
  (728,6,"10720410337282");
  (734,8,"738600509545381888");
  (742,10,"47224448467126418669573");
  (752,8,"900731333075009537");
  (760,8,"765623344266477569");
  (768,8,"774630131206455296");
  (776,6,"11545056641026");
  (782,8,"936760130112847873");
  (790,8,"801652691053838336");
  (798,8,"666544839673774081");
  (806,8,"666545526858055681");
  (814,8,"738602433711702016");
  (822,8,"918745731613851649");
  (830,8,"846689374528602112");
  (838,8,"900732707504390145");
  (846,8,"891725783131750400");
  (854,8,"765624718710538241");
  (862,8,"864703910514786305");
  (870,8,"972790301573775361");
  (878,8,"1008820198106464256");
  (886,8,"1017829184069697536");
  (894,8,"936761504561102849");
  (902,8,"954775903072681985");
  (910,8,"1053858118533906432");
  (918,8,"1062865455229698048");
  (926,8,"918747106060009473");
  (934,8,"990804700100034561");
  (942,8,"1089887465317072896");
  (950,8,"1098894802012864512");
  (958,8,"1098895214331822080");
  (966,8,"1089888152509743104");
  (974,8,"1062866692182376448");
  (982,8,"1053859080604483584");
  (990,8,"1017830146144468992");
  (998,8,"1008822534564478976");
  (1006,8,"1026836795632910336");
  (1014,8,"891728257085341696");
  (1022,8,"1008821709901398020");
  (1030,8,"846694047488671744");
  (1038,6,"13606653526018");
  (1044,8,"756616282536673284");
  (1052,8,"666544839654899713");
  (1060,8,"756622192300523520");
  (1068,6,"10582975578114");
  (1074,8,"738601059288612864");
  (1082,8,"846690336565624832");
  (1090,8,"801656127006703616");
  (1098,8,"756614908065349636");
  (1106,8,"693566437398151168");
  (1114,8,"693565887671697408");
  (1122,8,"846688137540272128");
  (1130,8,"846689511942389760");
  (1138,8,"846690473861971968");
  (1146,8,"702574048837632000");
  (1154,8,"846688412281864192");
  (1162,8,"702571849818570752");
  (1170,8,"846691023626174464");
  (1178,8,"702575972991369216");
  (1186,8,"846690748752461824");
  (1194,8,"702575698117656576");
  (1202,8,"846691848268283904");
  (1210,8,"702576797633478656");
  (1218,8,"846691298516664320");
  (1226,8,"702576247881859072");
  (1234,8,"846689924131323904");
  (1242,8,"702574873496518656");
  (1250,8,"846691573402959872");
  (1258,8,"702576522768154624");
  (1266,8,"1026837345317421056");
  (1274,8,"1044852293595299840");
  (1282,8,"1080880815738454016");
  (1290,8,"1116909063009992704");
  (1298,8,"1098894114753085440");
  (1306,8,"1062863393590870016");
  (1314,8,"1017826572687638528");
  (1322,8,"1134919750680313856");
  (1330,8,"1008818273912881152");
  (1338,8,"738601334187491328");
  (1346,8,"774630406069682176");
  (1354,6,"10170654523398");
  (1360,18,"272229881431172651438816097111888634052611");
  (1378,18,"250451477641232134801685467503250771017731");
  (1396,18,"228673073851293359030721590788516009213955");
  (1414,18,"206894670061354389828084800870961060511747");
  (1432,18,"185116266271415536675243144233502415781891");
  (1450,18,"163337862481476683528304445699630827569155");
  (1468,18,"141559458691537714305597598229879886708739");
  (1486,18,"119781054901598783795670585704762996424707");
  (1504,18,"185116266256203961586261811464240464134147");
  (1522,18,"163337862466264837639939519253433741737987");
  (1540,18,"141559458676325636303475305774881257291779");
  (1558,18,"119781054886386357622912244236562051629059");
  (1576,8,"729593997466533888");
  (1584,8,"810658103566532608");
  (1592,8,"882715835041316864");
  (1600,8,"891722896859201536");
  (1608,8,"684557451290214400")];;


(* ------------------------------------------------------------------------- *)
(* The table program (read-only data): its records as numbers at their byte  *)
(* offsets (jsm_tab_records, generated), and the 16-bit reads of a record.   *)
(* ------------------------------------------------------------------------- *)

let JSM_READ_BYTES16_SUB = prove
 (`!(a:int64) k N Z s.
        read (memory :> bytes(a,N)) s = Z /\ k + 2 <= N
        ==> read (memory :> bytes16 (word_add a (word k))) s =
            word((Z DIV 2 EXP (8 * k)) MOD 2 EXP (8 * 2))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let JSM_TABPROG_LENGTH = prove
 (`LENGTH p256_montjscalarmul_tabprog_data = 1616`,
  REWRITE_TAC[p256_montjscalarmul_tabprog_data] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let JSM_TABPROG_SPLIT = prove
 (let bytes = dest_list(rhs(concl p256_montjscalarmul_tabprog_data)) in
  let rec chunks bs rs =
    match rs with
      [] -> []
    | (_,l,_)::rt -> let c,r = chop_list l bs in
                     mk_list(c,`:byte`)::chunks r rt in
  let cs = chunks bytes jsm_tab_records in
  let app = `APPEND:byte list->byte list->byte list` in
  mk_eq(`p256_montjscalarmul_tabprog_data`,
        end_itlist (fun a b -> mk_comb(mk_comb(app,a),b)) cs),
  REWRITE_TAC[p256_montjscalarmul_tabprog_data; APPEND]);;

let jsm_tabprog_records_tm =
  let addr off = if off = 0 then `prog:int64`
    else mk_comb(mk_comb(`word_add:int64->int64->int64`,`prog:int64`),
                 mk_comb(`word:num->int64`,mk_small_numeral off)) in
  list_mk_conj(map (fun (off,l,v) ->
     subst [addr off,`a:int64`; mk_small_numeral l,`l:num`;
            mk_numeral(num_of_string v),`v:num`]
       `read (memory :> bytes(a,l)) s = v`) jsm_tab_records);;

let JSM_TABPROG_RECORDS = time prove
 (mk_forall(`s:x86state`,mk_forall(`prog:int64`,
   mk_imp(`read (memory :> bytes(prog,1616)) s =
           num_of_bytelist p256_montjscalarmul_tabprog_data`,
          jsm_tabprog_records_tm))),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `bytes_loaded s prog p256_montjscalarmul_tabprog_data` MP_TAC THENL
   [ASM_REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES; JSM_TABPROG_LENGTH];
    ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [JSM_TABPROG_SPLIT] THEN
  REWRITE_TAC[bytes_loaded_append] THEN
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[num_of_bytelist] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let JSM_TABPROG_BYTES_LOADED = prove
 (`!s a. bytes_loaded s a p256_montjscalarmul_tabprog_data <=>
         read (memory :> bytes(a,1616)) s =
         num_of_bytelist p256_montjscalarmul_tabprog_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES; JSM_TABPROG_LENGTH]);;

(* ------------------------------------------------------------------------- *)
(* table: rdi = the main frame base fr, rsi = the input point (x, y, z), rdx *)
(* = the table program (the 1616 bytes of p256_montjscalarmul_tabprog_data). *)
(* The point is copied to the temporaries at fr + 2368; then the 188 records *)
(* are interpreted: each its operation number (the dispatch by a chain of    *)
(* compares), its frame offsets (each added to fr), the call. The entries    *)
(* (x, 2y) of P, 3P, ..., 63P at fr + 320 + 64 j, F at fr + 128. The stack:  *)
(* the 3 pushes and the deepest callee (conj, 264 bytes with its return      *)
(* address).                                                                 *)
(* ------------------------------------------------------------------------- *)

let jsm_table_depth = 24 + 264;;

let p256_montjscalarmul_table_goal =
  let ent j h = "bignum_from_memory (word_add fr (word " ^
                string_of_int(320 + 64 * j + 32 * h) ^ "),4) s" in
  let fsc = "bignum_from_memory (word_add fr (word 128),4) s" in
  let outs = String.concat ",\n                "
   ((flat(map (fun j -> ["&(" ^ ent j 0 ^ ")"; "&(" ^ ent j 1 ^ ")"]) (0--31))) @
    ["&(" ^ fsc ^ ")"]) in
  let bnds = String.concat " /\\\n               "
   (flat(map (fun j -> [ent j 0 ^ " < p_256"; ent j 1 ^ " < p_256"]) (0--31)) @
    [fsc ^ " < p_256"]) in
  jsm_chain_subst jsm_table_depth jsm_rel_table (parse_term
  ("!fr pt prog x y z pc stackpointer returnaddress.\n\
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))\n\
         [(word pc,LENGTH p256_montjscalarmul_routines_mc);\n\
          (word_add fr (word 128),32); (word_add fr (word 320),4104);\n\
          (pt,96); (prog,1616)] /\\\n\
     ALL (nonoverlapping (word_add fr (word 128),32))\n\
         [(word pc,LENGTH p256_montjscalarmul_routines_mc);\n\
          (word_add fr (word 320),4104); (pt,96); (prog,1616)] /\\\n\
     ALL (nonoverlapping (word_add fr (word 320),4104))\n\
         [(word pc,LENGTH p256_montjscalarmul_routines_mc); (pt,96);\n\
          (prog,1616)] /\\\n\
     x < p_256 /\\ y < p_256 /\\ z < p_256\n\
     ==> ensures x86\n\
          (\\s. bytes_loaded s (word pc) p256_montjscalarmul_routines_mc /\\\n\
               read RIP s = word(pc + off) /\\\n\
               read RSP s = stackpointer /\\\n\
               read (memory :> bytes64 stackpointer) s = returnaddress /\\\n\
               C_ARGUMENTS [fr; pt; prog] s /\\\n\
               read (memory :> bytes(prog,1616)) s =\n\
               num_of_bytelist p256_montjscalarmul_tabprog_data /\\\n\
               bignum_from_memory (pt,4) s = x /\\\n\
               bignum_from_memory (word_add pt (word 32),4) s = y /\\\n\
               bignum_from_memory (word_add pt (word 64),4) s = z)\n\
          (\\s. read RIP s = returnaddress /\\\n\
               read RSP s = word_add stackpointer (word 8) /\\\n\
               p256_jsm_table (&x) (&y) (&z) =\n\
               (" ^ outs ^ ") /\\\n               " ^ bnds ^ ")\n\
          (MAYCHANGE [RSP] ,,\n\
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,\n\
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,\n\
           MAYCHANGE [memory :> bytes(word_add fr (word 128),32);\n\
                      memory :> bytes(word_add fr (word 320),4104);\n\
                      memory :> bytes(word_sub stackpointer (word d),d)])"));;

(* The 16-bit fields of record i at the current state, from the program. *)

let JSM_TABREC_TAC =
  let ptm = `read (memory :> bytes(prog,1616)) s =
             num_of_bytelist p256_montjscalarmul_tabprog_data`
  and norm = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) in
  fun i (asl,w) ->
    let n = jsm_state_num (asl,w) in
    let sv = mk_var("s"^string_of_int n,`:x86state`) in
    let pth = snd(find (fun (_,th) -> concl th = subst [sv,`s:x86state`] ptm) asl) in
    let rth = el i (CONJUNCTS(MP (SPECL [sv; `prog:int64`] JSM_TABPROG_RECORDS) pth)) in
    let _,l,_ = el i jsm_tab_records in
    let a = rand(rand(lhand(lhand(concl rth)))) in
    let a = fst(dest_pair a) and z = rand(concl rth) in
    let fld j =
      let k = mk_small_numeral(2 * j) in
      let th0 = SPECL [a; k; mk_small_numeral l; z; sv] JSM_READ_BYTES16_SUB in
      let le = EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl th0)))) in
      let th1 = MP th0 (CONJ rth le) in
      let th2 = CONV_RULE(RAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th1 in
      if j = 0 then REWRITE_RULE[WORD_ADD_0] th2 else norm th2 in
    MAP_EVERY (ASSUME_TAC o fld) (0--(l / 2 - 1)) (asl,w);;

(* After the decoding: the argument registers word_add (word k) fr as
   word_add fr (word k), RBX normalized, and the record's fields dropped. *)

let JSM_TABARGS_TAC =
  let regs = [`RDI`; `RSI`; `RDX`; `RCX`; `R8`; `R9`; `R10`; `R11`] in
  let swap = GEN_REWRITE_RULE (RAND_CONV o TRY_CONV) [WORD_ADD_SYM]
  and nrm = CONV_RULE(RAND_CONV(TRY_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) in
  let isreg rl tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),r),Var(_,_)) -> mem r rl
     | _ -> false) in
  let isfld tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                      Comb(Const("bytes16",_),_))),_) -> true
     | _ -> false) in
  fun (asl,w) ->
    let n = jsm_state_num (asl,w) in
    let sv = mk_var("s"^string_of_int n,`:x86state`) in
    let cur tm = rand(lhand tm) = sv in
    (DISCARD_ASSUMPTIONS_TAC (fun th -> isfld(concl th)) THEN
     RULE_ASSUM_TAC(fun th ->
       let c = concl th in
       if isreg regs c && cur c &&
          (match rand c with
             Comb(Comb(Const("word_add",_),Comb(Const("word",_),_)),_) -> true
           | _ -> false)
       then swap th
       else if isreg [`RBX`] c && cur c then nrm th else th)) (asl,w);;

(* The proof: the prologue (pushes, frame and program pointers, the copy of
   the point, the count), the 3 inputs as 4-word reads, the records, the
   tail. *)

let JSM_TABLE_PRE_TAC =
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
  MAP_EVERY X_GEN_TAC
   [`fr:int64`; `pt:int64`; `prog:int64`; `x:num`; `y:num`; `z:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC jsm_table_depth THEN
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
  BIGNUM_DIGITIZE_TAC "x_" `read (memory :> bytes (pt,8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "y_" `read (memory :> bytes (word_add pt (word 32),8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "z_" `read (memory :> bytes (word_add pt (word 64),8 * 4)) s0` THEN
  X86_STEPS_TAC exec (1--30) THEN
  JSM_MEMVAL_TAC `word_add fr (word 2368):int64` `x:num` THEN
  JSM_MEMVAL_TAC `word_add fr (word 2400):int64` `y:num` THEN
  JSM_MEMVAL_TAC `word_add fr (word 2432):int64` `z:num` THEN
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    let c = concl th in
    is_eq c && is_var(rand c) &&
    (let nm = fst(dest_var(rand c)) in
     String.length nm > 2 && mem (String.sub nm 0 2) ["x_"; "y_"; "z_"]) &&
    (match lhand c with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                                      Comb(Const("bytes64",_),_))),_) -> true
     | _ -> false));;

let JSM_TABLE_TAC acts =
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC
  and mc = p256_montjscalarmul_routines_mc in
  JSM_TABLE_PRE_TAC THEN
  MAP_EVERY (JSM_ACTION_TAC exec mc) acts THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  JSM_CHAIN_FINAL_TAC p256_jsm_table ["x";"y";"z"];;

(* generated by gen/mktabacts.py: the actions of the table interpreter *)

let jsm_acts_table_body =
 [Jtac(JSM_TABREC_TAC 0);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tz2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 1);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tz4");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 2);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","txx");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 3);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tu");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 4);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tg");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 5);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tl0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 6);
  Jsteps 24;
  Jtac JSM_TABARGS_TAC;
  Jcall("triple","tl");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 7);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tb");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 8);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tll");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 9);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tX0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 10);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tX");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 11);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tm");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 12);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","th");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 13);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tlm");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 14);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","th2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 15);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tgg");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 16);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx1a");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 17);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","ts");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 18);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tss");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 19);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","th3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 20);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tA0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 21);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tA1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 22);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tXa");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 23);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","ts2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 24);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tda");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 25);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn1a");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 26);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tsd");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 27);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tNa");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 28);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tea");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 29);
  Jsteps 30;
  Jtac JSM_TABARGS_TAC;
  Jcall("dot","tLa");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 30);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tg0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 31);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tb0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 32);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tq0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 33);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tXb0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 34);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tX1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 35);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tD0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 36);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr2dot","tN1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 37);
  Jsteps 22;
  Jtac JSM_TABARGS_TAC;
  Jcall("dotsq","tL1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 38);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tg1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 39);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tb1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 40);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tq1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 41);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tXb1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 42);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tX2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 43);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tLL1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 44);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tD1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 45);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tLD1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 46);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tgg1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 47);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tN2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 48);
  Jsteps 22;
  Jtac JSM_TABARGS_TAC;
  Jcall("dotsq","tL2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 49);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tg2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 50);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tb2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 51);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tq2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 52);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tq");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 53);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tXb2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 54);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tX3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 55);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tD2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 56);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr2dot","tN3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 57);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tqq");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 58);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","te1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 59);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","te3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 60);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tmm");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 61);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tH1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 62);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tH2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 63);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tH3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 64);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","taa");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 65);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tvv");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 66);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tf0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 67);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tf");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 68);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tqqq");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 69);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tff");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 70);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tu1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 71);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tfff");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 72);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx1b");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 73);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn1b");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 74);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tc6");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 75);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tl1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 76);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx7b","tn7b","tx5b","tn5b");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 77);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tu3a");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 78);
  Jsteps 20;
  Jtac JSM_TABARGS_TAC;
  Jcall("neg","tu3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 79);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx3b");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 80);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn3b");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 81);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tc12");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 82);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tl2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 83);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tl3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 84);
  Jsteps 20;
  Jtac JSM_TABARGS_TAC;
  Jcall("neg","tu12");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 85);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx13b","tn13b","tx11b","tn11b");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 86);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx15b","tn15b","tx9b","tn9b");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 87);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tr0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 88);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tg3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 89);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tr");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 90);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tb3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 91);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","trr");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 92);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","te24");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 93);
  Jsteps 22;
  Jtac JSM_TABARGS_TAC;
  Jcall("dotsq","tL3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 94);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td0");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 95);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 96);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 97);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tq3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 98);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 99);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 100);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tXb3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 101);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tX4");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 102);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","te48");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 103);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 104);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 105);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td4");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 106);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta4");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 107);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td5");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 108);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td10");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 109);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td11");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 110);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta5");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 111);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs10");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 112);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td6");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 113);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td9");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 114);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta6");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 115);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs9");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 116);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td7");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 117);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","td8");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 118);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta7");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 119);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs8");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 120);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta8");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 121);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs7");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 122);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta9");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 123);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs6");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 124);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta10");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 125);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs5");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 126);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","ta11");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 127);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs4");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 128);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tg3f");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 129);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 130);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tg3ff");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 131);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tLL3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 132);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sub","tD3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 133);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tLD3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 134);
  Jsteps 12;
  Jtac JSM_TABARGS_TAC;
  Jcall("sqr","tgg3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 135);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","trrr");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 136);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tg3fff");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 137);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 138);
  Jsteps 18;
  Jtac JSM_TABARGS_TAC;
  Jcall("add","tN4");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 139);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tu48a");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 140);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tu24");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 141);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tc24");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 142);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tc48");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 143);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 144);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 145);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 146);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 147);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx5");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 148);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn5");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 149);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx7");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 150);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn7");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 151);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx9");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 152);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn9");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 153);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx11");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 154);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn11");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 155);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx13");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 156);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn13");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 157);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tx15");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 158);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tn15");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 159);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk10");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 160);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk9");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 161);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk8");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 162);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk7");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 163);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk6");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 164);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk5");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 165);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk4");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 166);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 167);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 168);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tk1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 169);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tbs1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 170);
  Jsteps 20;
  Jtac JSM_TABARGS_TAC;
  Jcall("neg","tu48");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 171);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx63","tn63","tx33","tn33");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 172);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx61","tn61","tx35","tn35");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 173);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx59","tn59","tx37","tn37");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 174);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx57","tn57","tx39","tn39");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 175);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx55","tn55","tx41","tn41");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 176);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx53","tn53","tx43","tn43");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 177);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx51","tn51","tx45","tn45");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 178);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx49","tn49","tx47","tn47");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 179);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx31","tn31","tx17","tn17");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 180);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx29","tn29","tx19","tn19");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 181);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx27","tn27","tx21","tn21");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 182);
  Jsteps 26;
  Jtac JSM_TABARGS_TAC;
  Jconj("tx25","tn25","tx23","tn23");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 183);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tF1");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 184);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tF2");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 185);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tF3");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 186);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tF4");
  Jsteps 2;
  Jtac(JSM_TABREC_TAC 187);
  Jsteps 10;
  Jtac JSM_TABARGS_TAC;
  Jcall("mul","tF");
  Jsteps 2;
  Jsteps 1;
  Jsteps 4];;

let P256_MONTJSCALARMUL_TABLE = time prove
 (p256_montjscalarmul_table_goal, JSM_TABLE_TAC jsm_acts_table_body);;

(* ------------------------------------------------------------------------- *)
(* The main code, from pc + 0x11 (after the pushes and the frame allocation) *)
(* to pc + 0x245. It runs with RSP = stackpointer + 1072; the routines use   *)
(* the 1072 bytes below (select's 1064 plus its return address). Frame       *)
(* (from the main RSP): res at 0, point at 8, NEGM at 16, u at 24 (5 words), *)
(* the 43 digit bytes at 64, F at 128, the state at 160, the table (then the *)
(* entries of a batch) at 320, the table temporaries (then the planes) at    *)
(* 2368.                                                                     *)
(* ------------------------------------------------------------------------- *)

let jsm_main_frame =
 [`read RSP s = word_add stackpointer (word 1072)`;
  `read (memory :> bytes64 (word_add stackpointer (word 1072))) s = res`;
  `read (memory :> bytes64 (word_add stackpointer (word 1080))) s = point`;
  `read (memory :> bytes (point,8 * 4)) s = x`;
  `read (memory :> bytes (word_add point (word 32),8 * 4)) s = y`;
  `read (memory :> bytes (word_add point (word 64),8 * 4)) s = z`;
  `read (memory :> bytes (word tables,1616)) s =
   num_of_bytelist p256_montjscalarmul_tabprog_data`];;

(* After the reduction k = n MOD n_256 (pc + 0x70). *)

let jsm_main_a = mk_abs(`s:x86state`, list_mk_conj
  (jsm_main_frame @
   [`bignum_of_wordlist [read R8 s; read R9 s; read R10 s; read R11 s] =
     n MOD n_256`]));;

(* After the choice of the odd one (pc + 0xdd). *)

let jsm_main_b1 = mk_abs(`s:x86state`, list_mk_conj
  (jsm_main_frame @
   [`read (memory :> bytes64 (word_add stackpointer (word 1088))) s =
     (if ODD(n MOD n_256) then word 0 else word 18446744073709551615)`;
    `bignum_of_wordlist [read R8 s; read R9 s; read R10 s; read R11 s] =
     p256_jsm_kodd n`;
    `bignum_of_wordlist [read RBX s; read RCX s; read RDX s; read RBP s] =
     p256_jsm_kev n`]));;

(* After the recoding: NEGM and u stored (pc + 0x160). *)

let jsm_main_b = mk_abs(`s:x86state`, list_mk_conj
  (jsm_main_frame @
   [`read (memory :> bytes64 (word_add stackpointer (word 1088))) s =
     (if p256_jsm_flip n then word 18446744073709551615 else word 0)`;
    `read (memory :> bytes (word_add stackpointer (word 1096),8 * 5)) s =
     p256_jsm_u n`]));;

let JSM_MAIN_A_TAC =
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 4)) s0` THEN
  X86_ACCSTEPS_TAC P256_MONTJSCALARMUL_EXEC [12;14;15;17] (1--21) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `carry_s17 <=> n < n_256` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[n_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o snd) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `n < 2 EXP (64 * 4)` THEN REWRITE_TAC[n_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COND_SWAP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[n_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

let JSM_MAIN_INIT_TAC =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `n:num`; `x:num`; `y:num`;
    `z:num`; `tables:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bignum_triple_from_memory; PAIR_EQ;
              JSM_TABPROG_BYTES_LOADED] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES];;

(* ------------------------------------------------------------------------- *)
(* The recoding (pc + 0x70 .. 0x160), in two parts: the odd one of k and     *)
(* n_256 - k with NEGM = -1 iff k is even (pc + 0xdd); then the n_256 + z    *)
(* case for a small other one z, the flip of NEGM, u = K DIV 2 + 2^257.      *)
(* ------------------------------------------------------------------------- *)

let JSM_ABBREV_REGS_TAC p rs =
  MAP_EVERY (fun (k,r) ->
    ABBREV_TAC(mk_eq(mk_var(p^string_of_int k,`:int64`),
      list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                   [r;`s0:x86state`]))))
   (zip (0--(length rs - 1)) rs);;

let JSM_SHIFT1_U = prove
 (`!s0 s1 s2 s3:int64.
     bignum_of_wordlist
      [word_subword (word_join s1 s0:int128) (1,64);
       word_subword (word_join s2 s1:int128) (1,64);
       word_subword (word_join s3 s2:int128) (1,64);
       word_ushr s3 1; word 2] =
     bignum_of_wordlist [s0; s1; s2; s3] DIV 2 + 2 EXP 257`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join s1 s0:int128) (1,64);
      word_subword (word_join s2 s1:int128) (1,64);
      word_subword (word_join s3 s2:int128) (1,64);
      word_ushr s3 1] =
    bignum_of_wordlist [s0; s1; s2; s3] DIV 2`
  (SUBST1_TAC o SYM) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(s0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let JSM_EVEN_WORD = prove
 (`!(f0:int64) l.
     EVEN(bignum_of_wordlist (CONS f0 l)) <=> ~bit 0 f0`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
  REWRITE_TAC[BIT_LSB; NOT_ODD]);;

let JSM_MAIN_B1_TAC =
  ENSURES_INIT_TAC "s0" THEN
  JSM_ABBREV_REGS_TAC "k_" [`R8`; `R9`; `R10`; `R11`] THEN
  X86_ACCSTEPS_TAC P256_MONTJSCALARMUL_EXEC [5;6;7;8] (1--24) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p256_jsm_kodd; p256_jsm_kev] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n MOD n_256`)) THEN
  REWRITE_TAC[GSYM NOT_EVEN; JSM_EVEN_WORD] THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  SUBGOAL_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3] < n_256`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s8` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `carry_s8 <=> n_256 < bignum_of_wordlist [k_0; k_1; k_2; k_3]`
     SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
      REWRITE_TAC[n_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s5; sum_s6; sum_s7; sum_s8] =
    n_256 - bignum_of_wordlist [k_0; k_1; k_2; k_3]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
     `bignum_of_wordlist [k_0; k_1; k_2; k_3] < n_256`] THEN
    REWRITE_TAC[n_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    REWRITE_TAC[BITVAL_CLAUSES; ASSUME `~carry_s8`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  BOOL_CASES_TAC `bit 0 (k_0:int64)` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

let JSM_SMALL_TEST = prove
 (`!q0 q1 q2 q3:int64.
     val(word_or (word_or (word_or (word_ushr q0 8) q1) q2) q3) < 1 <=>
     bignum_of_wordlist [q0; q1; q2; q3] < 256`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `x < 1 <=> x = 0`; VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_USHR] THEN
  SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let JSM_SMALL_WORDS = prove
 (`!q0 q1 q2 q3:int64.
     bignum_of_wordlist [q0; q1; q2; q3] < 256
     ==> val q0 < 256 /\ q1 = word 0 /\ q2 = word 0 /\ q3 = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; bignum_of_wordlist] THEN
  ARITH_TAC);;

let JSM_MAIN_B2_TAC =
  ENSURES_INIT_TAC "s0" THEN
  JSM_ABBREV_REGS_TAC "q_" [`RBX`; `RCX`; `RDX`; `RBP`] THEN
  JSM_ABBREV_REGS_TAC "o_" [`R8`; `R9`; `R10`; `R11`] THEN
  X86_STEPS_TAC P256_MONTJSCALARMUL_EXEC (1--26) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[JSM_SMALL_TEST] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[p256_jsm_flip] THEN
    ASM_CASES_TAC `ODD(n MOD n_256)` THEN ASM_CASES_TAC `p256_jsm_kev n < 256` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[JSM_SMALL_TEST] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[JSM_SHIFT1_U; p256_jsm_u] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[p256_jsm_kk] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `p256_jsm_kev n`
    then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP JSM_SMALL_WORDS) THEN
  ASM_REWRITE_TAC[bignum_of_wordlist; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `17562291160714782033 + val(q_0:int64) < 18446744073709551616`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]] THEN
  REWRITE_TAC[n_256] THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The calls (pc + 0x160 .. 0x245).                                          *)
(* ------------------------------------------------------------------------- *)

(* A call of a routine of the blob at offset off of mc: the call is stepped,
   the routine's theorem instantiated with the values of ilist (reads replaced
   from the assumptions, addresses normalized). *)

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
  JSM_GCALL_TAC (SPECL [`pc:num`; `tables:num`] p256_montjscalarmul_tmc,
                 P256_MONTJSCALARMUL_EXEC,jsm_blob0 - 4,
                 p256_montjscalarmul_routines_mc);;

let jsm_main_tail =
  [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral(jsm_blob0 - 4));
   `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let jsm_rd r =
  mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,r),
          `s:x86state`);;

(* read (memory :> bytes(a + k,n)) s, with a + k normalized and 8 * m for the
   bignum sizes 32 and 40. *)

let jsm_mrd a k n =
  let addr = if k = 0 then a else
    (try let b,c = dest_binop `word_add:int64->int64->int64` a in
         let m = dest_small_numeral(rand c) in
         mk_binop `word_add:int64->int64->int64` b
           (mk_comb(`word:num->int64`,mk_small_numeral(m + k)))
     with Failure _ ->
       mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
               mk_comb(`word:num->int64`,mk_small_numeral k))) in
  let len = if n = 32 then `8 * 4` else if n = 40 then `8 * 5`
            else mk_small_numeral n in
  subst [addr,`a:int64`; len,`n:num`]
    `read (memory :> bytes (a,n)) s`;;

(* The same with the length n as a numeral (the digit-byte and table reads). *)

let jsm_mrdn a k n =
  let addr = if k = 0 then a else
    (try let b,c = dest_binop `word_add:int64->int64->int64` a in
         let m = dest_small_numeral(rand c) in
         mk_binop `word_add:int64->int64->int64` b
           (mk_comb(`word:num->int64`,mk_small_numeral(m + k)))
     with Failure _ ->
       mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
               mk_comb(`word:num->int64`,mk_small_numeral k))) in
  subst [addr,`a:int64`; mk_small_numeral n,`n:num`]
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
     read (memory :> bytes(a,2048)) s = TA /\ e < 32
     ==> read (memory :> bytes(word_add a (word (64 * e)),8 * 4)) s =
         p256_jsm_ent_x TA e /\
         read (memory :> bytes(word_add a (word (64 * e + 32)),8 * 4)) s =
         p256_jsm_ent_n TA e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_ent_x; p256_jsm_ent_n] THENL
   [MP_TAC(SPECL [`a:int64`; `64 * e`; `8 * 4`; `2048`; `TA:num`; `s:x86state`]
      JSM_READ_BYTES_SUB);
    MP_TAC(SPECL [`a:int64`; `64 * e + 32`; `8 * 4`; `2048`; `TA:num`;
                  `s:x86state`] JSM_READ_BYTES_SUB)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[ARITH_RULE `8 * 64 * e = 512 * e /\ 8 * 8 * 4 = 256 /\
                          8 * (64 * e + 32) = 512 * e + 256`]);;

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
             `read (memory :> bytes (a,2048)) s = TA` in
  let th = snd(find (fun (_,th) -> concl th = tm) asl) in
  MAP_EVERY (fun e -> STRIP_ASSUME_TAC(JSM_ENT_RULE base sv `TA:num` e th))
   (0--31) (asl,w);;

(* The table's postcondition (the tuple and the bounds) in terms of TA. *)

let JSM_TABLE_POST_TAC (asl,w) =
  let isent c = is_eq c &&
    (try let f = fst(strip_comb(rhs c)) in
         f = `p256_jsm_ent_x` || f = `p256_jsm_ent_n` with Failure _ -> false) in
  let eths = map snd (filter (fun (_,th) -> isent(concl th)) asl) in
  let is_target th =
    let c = concl th in
    (is_eq c &&
     (try fst(dest_const(fst(strip_comb(lhs c)))) = "p256_jsm_table"
      with Failure _ -> false)) ||
    (is_comb c && is_comb(rator c) && rator(rator c) = `(<):num->num->bool` &&
     rand c = `p_256` && not(isent c)) in
  RULE_ASSUM_TAC(fun th -> if is_target th then REWRITE_RULE eths th else th)
   (asl,w);;

let JSM_SEL_BOUNDS_TAC d =
  let tm1 = subst [d,`D:num`]
   `!j. j < 32 ==> p256_jsm_ent_x (p256_jsm_selected TA D) j < p_256 /\
                   p256_jsm_ent_n (p256_jsm_selected TA D) j < p_256` in
  SUBGOAL_THEN tm1 ASSUME_TAC THENL
   [SIMP_TAC[JSM_SELECTED_ENT] THEN ASM_SIMP_TAC[JSM_IDX_LT]; ALL_TAC];;

let JSM_STATE_ABBREV_TAC p sv =
  MAP_EVERY (fun (nm,k) ->
    ABBREV_TAC(mk_eq(mk_var(nm^p,`:num`),
      vsubst [sv,`s:x86state`]
       (jsm_mrd `word_add stackpointer (word 1232):int64` k 32))))
   [("x",0);("n",32);("z",64);("l",96);("g",128)];;

let JSM_NEGM_EQ = prove
 (`!b. ((if b then word 18446744073709551615 else word 0):int64) = word 0 <=> ~b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN CONV_TAC WORD_REDUCE_CONV);;

let JSM_EXPAND_ABBREV_TAC tm (asl,w) =
  let th = snd(find (fun (_,th) -> let c = concl th in is_eq c && rhs c = tm &&
                       is_comb(lhs c) && fst(strip_comb(lhs c)) = `(MOD)`) asl) in
  SUBST1_TAC(SYM th) (asl,w);;

let jsm_windows_ilist k =
  [jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; mk_small_numeral k] @
  map (fun kk -> jsm_mrd (jsm_rd `RDI`) kk 32) [0;32;64;96;128] @
  [jsm_mrdn (jsm_rd `RSI`) 0 2048; jsm_mrdn (jsm_rd `RDX`) 0 32] @ jsm_main_tail;;

(* The table program's address from the rip-relative lea. *)

let JSM_RIPREL_TAC =
  FIRST_ASSUM(fun th ->
    if can (term_match [] `riprel32_within_bounds t p`) (concl th) then
      let fth = MATCH_MP (CONJUNCT1(SPEC_ALL RIP_REL_ADDR_FOLD)) th in
      RULE_ASSUM_TAC(REWRITE_RULE[fth])
    else NO_TAC);;

let JSM_MAIN_C_TAC =
  let exec = P256_MONTJSCALARMUL_EXEC
  and bfm = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] in
  ENSURES_INIT_TAC "s0" THEN
  (*** digits ***)
  X86_STEPS_TAC exec (1--2) THEN
  JSM_MAIN_CALL_TAC (bfm P256_MONTJSCALARMUL_DIGITS)
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_mrd (jsm_rd `RSI`) 0 40] @ jsm_main_tail) THEN
  JSM_FACT_TAC
   `read (memory :> bytes (word_add stackpointer (word 1136),43)) s4 =
    p256_jsm_dpre (p256_jsm_u n) 43`
   (fun th -> ASSUME_TAC(JSM_SUBREAD_RULE th 11 32) THEN
              ASSUME_TAC(JSM_SUBREAD_RULE th 0 32)) THEN
  ABBREV_TAC
   `D1 = (p256_jsm_dpre (p256_jsm_u n) 43 DIV 2 EXP (8 * 11)) MOD 2 EXP (8 * 32)` THEN
  ABBREV_TAC
   `D0 = (p256_jsm_dpre (p256_jsm_u n) 43 DIV 2 EXP (8 * 0)) MOD 2 EXP (8 * 32)` THEN
  (*** table ***)
  X86_STEPS_TAC exec (5--7) THEN JSM_RIPREL_TAC THEN
  JSM_MAIN_CALL_TAC (bfm P256_MONTJSCALARMUL_TABLE)
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`;
     jsm_mrd (jsm_rd `RSI`) 0 32; jsm_mrd (jsm_rd `RSI`) 32 32;
     jsm_mrd (jsm_rd `RSI`) 64 32] @ jsm_main_tail) THEN
  ABBREV_TAC `TA = read (memory :> bytes (word_add stackpointer (word 1392),2048)) s9` THEN
  ABBREV_TAC `f = read (memory :> bytes (word_add stackpointer (word 1200),8 * 4)) s9` THEN
  JSM_ENT_FACTS_TAC `word_add stackpointer (word 1392):int64` `s9:x86state` THEN
  JSM_TABLE_POST_TAC THEN
  SUBGOAL_THEN `!e. e < 32 ==> p256_jsm_ent_x TA e < p_256 /\ p256_jsm_ent_n TA e < p_256`
  ASSUME_TAC THENL [CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (*** planes ***)
  X86_STEPS_TAC exec (10--11) THEN
  JSM_MAIN_CALL_TAC P256_MONTJSCALARMUL_PLANES
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_mrd (jsm_rd `RSI`) 0 2048] @ jsm_main_tail) THEN
  (*** select of digits 11 .. 42 ***)
  X86_STEPS_TAC exec (14--16) THEN
  JSM_MAIN_CALL_TAC P256_MONTJSCALARMUL_SELECT
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; `TA:num`;
     jsm_mrdn (jsm_rd `RDX`) 0 32] @ jsm_main_tail) THEN
  JSM_SEL_BOUNDS_TAC `D1:num` THEN
  SUBGOAL_THEN `p256_jsm_ent_x (p256_jsm_selected TA D1) 31 < p_256 /\
                p256_jsm_ent_n (p256_jsm_selected TA D1) 31 < p_256 /\
                26959946660873538059280334323183841250350249843923952699046031785985
                < p_256`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `31 < 32`]; ASM_MESON_TAC[ARITH_RULE `31 < 32`];
      REWRITE_TAC[p_256] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < 31 ==> p256_jsm_ent_x (p256_jsm_selected TA D1) j < p_256 /\
                               p256_jsm_ent_n (p256_jsm_selected TA D1) j < p_256`
  ASSUME_TAC THENL [ASM_MESON_TAC[ARITH_RULE `j < 31 ==> j < 32`]; ALL_TAC] THEN
  JSM_FACT_TAC `read (memory :> bytes (word_add stackpointer (word 1392),2048)) s18 =
                p256_jsm_selected TA D1`
   (fun th -> STRIP_ASSUME_TAC(JSM_ENT_RULE `word_add stackpointer (word 1392):int64`
      `s18:x86state` `p256_jsm_selected TA D1` 31 th)) THEN
  (*** start ***)
  X86_STEPS_TAC exec (19--21) THEN
  JSM_MAIN_CALL_TAC (bfm P256_MONTJSCALARMUL_START)
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`;
     jsm_mrd (jsm_rd `RSI`) 0 32; jsm_mrd (jsm_rd `RSI`) 32 32;
     jsm_mrd (jsm_rd `RDX`) 0 32] @ jsm_main_tail) THEN
  ABBREV_TAC `l0 = read (memory :> bytes (word_add stackpointer (word 1328),8 * 4)) s23` THEN
  ABBREV_TAC `g0 = read (memory :> bytes (word_add stackpointer (word 1360),8 * 4)) s23` THEN
  (*** windows 41 .. 11 ***)
  X86_STEPS_TAC exec (24--27) THEN
  JSM_MAIN_CALL_TAC (bfm P256_MONTJSCALARMUL_WINDOWS) (jsm_windows_ilist 31) THEN
  JSM_STATE_ABBREV_TAC "1" `s29:x86state` THEN
  (*** select of digits 0 .. 31 ***)
  X86_STEPS_TAC exec (30--32) THEN
  JSM_MAIN_CALL_TAC P256_MONTJSCALARMUL_SELECT
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; `TA:num`;
     jsm_mrdn (jsm_rd `RDX`) 0 32] @ jsm_main_tail) THEN
  JSM_SEL_BOUNDS_TAC `D0:num` THEN
  SUBGOAL_THEN `!j. j < 11 ==> p256_jsm_ent_x (p256_jsm_selected TA D0) j < p_256 /\
                               p256_jsm_ent_n (p256_jsm_selected TA D0) j < p_256`
  ASSUME_TAC THENL [ASM_MESON_TAC[ARITH_RULE `j < 11 ==> j < 32`]; ALL_TAC] THEN
  (*** windows 10 .. 0 ***)
  X86_STEPS_TAC exec (35--38) THEN
  JSM_MAIN_CALL_TAC (bfm P256_MONTJSCALARMUL_WINDOWS) (jsm_windows_ilist 11) THEN
  JSM_STATE_ABBREV_TAC "2" `s40:x86state` THEN
  (*** end ***)
  X86_STEPS_TAC exec (41--44) THEN
  JSM_MAIN_CALL_TAC (bfm P256_MONTJSCALARMUL_END)
   ([jsm_rd `RDI`; jsm_rd `RSI`; jsm_rd `RDX`; jsm_rd `RCX`;
     jsm_mrd (jsm_rd `RSI`) 0 32; jsm_mrd (jsm_rd `RSI`) 32 32;
     jsm_mrd (jsm_rd `RSI`) 64 32; jsm_mrd (jsm_rd `RDX`) 0 32] @
    jsm_main_tail) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  (*** the mathematics ***)
  RULE_ASSUM_TAC(REWRITE_RULE[JSM_NEGM_EQ; COND_SWAP]) THEN
  SUBGOAL_THEN
   `!j. j < 32 ==> limb 8 D1 j =
                   p256_jsm_digit_byte (11 + j)
                     ((p256_jsm_u n DIV 2 EXP (6 * (11 + j))) MOD 64)`
  ASSUME_TAC THENL
   [JSM_EXPAND_ABBREV_TAC `D1:num` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC JSM_DPRE_BATCH THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < 32 ==> limb 8 D0 j =
                   p256_jsm_digit_byte (0 + j)
                     ((p256_jsm_u n DIV 2 EXP (6 * (0 + j))) MOD 64)`
  ASSUME_TAC THENL
   [JSM_EXPAND_ABBREV_TAC `D0:num` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC JSM_DPRE_BATCH THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `P:(int#int)option` THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`P:(int#int)option`; `x:num`; `y:num`; `z:num`; `n:num`; `TA:num`; `f:num`;
    `D1:num`; `D0:num`; `l0:num`; `g0:num`; `x1:num`; `n1:num`; `z1:num`;
    `l1:num`; `g1:num`; `x2:num`; `n2:num`; `z2:num`; `l2:num`; `g2:num`;
    `read (memory :> bytes (word_add res (word 32),8 * 4)) s46`;
    `read (memory :> bytes (word_add res (word 64),8 * 4)) s46`] JSM_MAIN_MATH) THEN
  ASM_REWRITE_TAC[];;

(* The core with the input coordinates reduced (otherwise the specification
   says nothing and the safety theorem gives the rest). *)

let P256_MONTJSCALARMUL_CORRECT_BOUNDED = time prove
 (`!res scalar point n x y z tables pc stackpointer.
        x < p_256 /\ y < p_256 /\ z < p_256 /\
        riprel32_within_bounds tables (pc + 0x17e) /\
        ALL (nonoverlapping (stackpointer,5496))
            [(word pc,13781); (word tables,1616); (res,96); (scalar,32);
             (point,96)] /\
        nonoverlapping (res,96) (word pc,13781)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (p256_montjscalarmul_tmc pc tables) /\
                  read RIP s = word(pc + 0x11) /\
                  read RSP s = word_add stackpointer (word 1072) /\
                  bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,4) s = n /\
                  bignum_triple_from_memory (point,4) s = (x,y,z))
             (\s. read RIP s = word (pc + 0x245) /\
                  !P. P IN group_carrier p256_group /\
                      represents_p256 P (x,y,z)
                      ==> represents_p256
                            (group_pow p256_group P n)
                            (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(stackpointer,5496)])`,
  JSM_MAIN_INIT_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x70` jsm_main_a THEN CONJ_TAC THENL
   [JSM_MAIN_A_TAC; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0xdd` jsm_main_b1 THEN CONJ_TAC THENL
   [JSM_MAIN_B1_TAC; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x160` jsm_main_b THEN CONJ_TAC THENL
   [JSM_MAIN_B2_TAC; JSM_MAIN_C_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof (after V4B's proof of              *)
(* p384_jscalarmul and C4A's of p384_jscalarmulbase): the field operations,  *)
(* the routines of the blob (each simulated from its entry to its return,    *)
(* the calls by the callees' safety theorems), the main code, the subroutine *)
(* and Windows forms.                                                        *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(* The cores of the local fused routines and of the copies of the library
   routines without safety theorems of their own (bignum_add_p256,
   bignum_sub_p256, bignum_neg_p256, bignum_half_p256, bignum_triple_p256,
   bignum_optneg_p256). *)

let jsm_kernel_signature outs ins =
  (map (fun v -> (v, "uint64_t[static 4]", "false")) outs @
   map (fun v -> (v, "uint64_t[static 4]", "true")) ins,
   "void",
   map (fun v -> (v, "4", 8)) ins,
   map (fun v -> (v, "4", 8)) outs,
   []);;

let JSM_CORE_SAFE signature coreth exec =
  let spec,pub = mk_safety_spec ~keep_maychanges:true signature coreth exec in
  prove(spec, PROVE_SAFETY_SPEC_TAC ~public_vars:pub exec);;

let P256_MONTJSCALARMUL_DOT_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"; "u"; "v"])
  P256_MONTJSCALARMUL_DOT_CORE P256_MONTJSCALARMUL_DOT_EXEC;;

let P256_MONTJSCALARMUL_DOTSQ_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"; "u"])
  P256_MONTJSCALARMUL_DOTSQ_CORE P256_MONTJSCALARMUL_DOTSQ_EXEC;;

let P256_MONTJSCALARMUL_SQR2DOT_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"; "u"])
  P256_MONTJSCALARMUL_SQR2DOT_CORE P256_MONTJSCALARMUL_SQR2DOT_EXEC;;

let P256_MONTJSCALARMUL_SQRPLUS_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"])
  P256_MONTJSCALARMUL_SQRPLUS_CORE P256_MONTJSCALARMUL_SQRPLUS_EXEC;;

let P256_MONTJSCALARMUL_NEGSQR_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"])
  P256_MONTJSCALARMUL_NEGSQR_CORE P256_MONTJSCALARMUL_NEGSQR_EXEC;;

let P256_MONTJSCALARMUL_LAZYADD_CORE_SAFE = time JSM_CORE_SAFE
  (jsm_kernel_signature ["z"] ["x"; "y"])
  P256_MONTJSCALARMUL_LAZYADD_CORE P256_MONTJSCALARMUL_LAZYADD_EXEC;;

let P256_MONTJSCALARMUL_ADD_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_add_p256" subroutine_signatures)
  BIGNUM_ADD_P256_CORRECT BIGNUM_ADD_P256_EXEC;;

let P256_MONTJSCALARMUL_SUB_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_sub_p256" subroutine_signatures)
  BIGNUM_SUB_P256_CORRECT BIGNUM_SUB_P256_EXEC;;

let P256_MONTJSCALARMUL_NEG_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_neg_p256" subroutine_signatures)
  BIGNUM_NEG_P256_CORRECT BIGNUM_NEG_P256_EXEC;;

let P256_MONTJSCALARMUL_HALF_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_half_p256" subroutine_signatures)
  BIGNUM_HALF_P256_CORRECT BIGNUM_HALF_P256_EXEC;;

let P256_MONTJSCALARMUL_TRIPLE_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_triple_p256" subroutine_signatures)
  BIGNUM_TRIPLE_P256_CORRECT BIGNUM_TRIPLE_P256_EXEC;;

let P256_MONTJSCALARMUL_OPTNEG_CORE_SAFE = time JSM_CORE_SAFE
  (assoc "bignum_optneg_p256" subroutine_signatures)
  BIGNUM_OPTNEG_P256_CORRECT BIGNUM_OPTNEG_P256_EXEC;;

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
  let rd = mk_list(map (fun x -> mk_pair(x,`32`)) pub @
                   [mk_pair(sp,if frame = 0 then `8` else fr8)],`:int64#num`)
  and wr = mk_list([mk_pair(v "z",`32`)] @
                   (if frame = 0 then [] else [mk_pair(sp,fr)]),`:int64#num`) in
  let mchg =
    if frame = 0 then `MAYCHANGE [memory :> bignum(z,4)]`
    else subst [sp,`a:int64`; fr,`n:num`]
           `MAYCHANGE [memory :> bytes(z,8 * 4); memory :> bytes(a,n)]` in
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
       `nonoverlapping (word pc:int64,LENGTH (mc:byte list)) (z:int64,8 * 4) /\
        nonoverlapping (stackpointer:int64,8) (z,8 * 4)`
    else
      let ins = mk_list(mk_pair(mk_comb(`word:num->int64`,`pc:num`),
                                mk_comb(`LENGTH:byte list->num`,mc)) ::
                        map (fun x -> mk_pair(v x,`8 * 4`)) xs,`:int64#num`) in
      subst [ins,`ins:(int64#num)list`; sp,`a:int64`; fr8,`n:num`;
             mc,`mc:byte list`]
       `ALL (nonoverlapping (a,n)) ins /\
        ALL (nonoverlapping (z:int64,8 * 4))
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
  (jsm_call_safe_stmt `bignum_montmul_p256_tmc` ["z";"x";"y"] ["x";"y"] 40)
  (bignum_montmul_p256_tmc,BIGNUM_MONTMUL_P256_SAFE,`[RBX; R12; R13; R14; R15]`,40);;
let JSM_SQR_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `bignum_montsqr_p256_tmc` ["z";"x"] ["x"] 48)
  (bignum_montsqr_p256_tmc,BIGNUM_MONTSQR_P256_SAFE,jsm_all6,48);;
let JSM_ADD_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_add_p256_tmc` ["z";"x";"y"] ["x";"y"] 0)
  (bignum_add_p256_tmc,P256_MONTJSCALARMUL_ADD_CORE_SAFE);;
let JSM_SUB_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_sub_p256_tmc` ["z";"x";"y"] ["x";"y"] 0)
  (bignum_sub_p256_tmc,P256_MONTJSCALARMUL_SUB_CORE_SAFE);;
let JSM_NEG_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_neg_p256_tmc` ["z";"x"] ["x"] 0)
  (bignum_neg_p256_tmc,P256_MONTJSCALARMUL_NEG_CORE_SAFE);;
let JSM_HALF_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_half_p256_tmc` ["z";"x"] ["x"] 0)
  (bignum_half_p256_tmc,P256_MONTJSCALARMUL_HALF_CORE_SAFE);;
let JSM_TRIPLE_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_triple_p256_tmc` ["z";"x"] ["x"] 0)
  (bignum_triple_p256_tmc,P256_MONTJSCALARMUL_TRIPLE_CORE_SAFE);;
let JSM_OPTNEG_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `bignum_optneg_p256_tmc` ["z";"q";"x"] ["x"] 0)
  (bignum_optneg_p256_tmc,P256_MONTJSCALARMUL_OPTNEG_CORE_SAFE);;
let JSM_DOT_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p256_montjscalarmul_dot_mc` ["z";"x";"y";"u";"v"]
     ["x";"y";"u";"v"] 136)
  (p256_montjscalarmul_dot_mc,P256_MONTJSCALARMUL_DOT_CORE_SAFE,jsm_all6,136);;
let JSM_DOTSQ_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p256_montjscalarmul_dotsq_mc` ["z";"x";"y";"u"]
     ["x";"y";"u"] 136)
  (p256_montjscalarmul_dotsq_mc,P256_MONTJSCALARMUL_DOTSQ_CORE_SAFE,jsm_all6,136);;
let JSM_SQR2DOT_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p256_montjscalarmul_sqr2dot_mc` ["z";"x";"y";"u"]
     ["x";"y";"u"] 120)
  (p256_montjscalarmul_sqr2dot_mc,P256_MONTJSCALARMUL_SQR2DOT_CORE_SAFE,jsm_all6,120);;
let JSM_SQRPLUS_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p256_montjscalarmul_sqrplus_mc` ["z";"x";"y"] ["x";"y"] 48)
  (p256_montjscalarmul_sqrplus_mc,P256_MONTJSCALARMUL_SQRPLUS_CORE_SAFE,jsm_all6,48);;
let JSM_NEGSQR_SAFE_TH = JSM_SHARP_STACK_SAFE
  (jsm_call_safe_stmt `p256_montjscalarmul_negsqr_mc` ["z";"x"] ["x"] 48)
  (p256_montjscalarmul_negsqr_mc,P256_MONTJSCALARMUL_NEGSQR_CORE_SAFE,jsm_all6,48);;
let JSM_LAZYADD_SAFE_TH = JSM_SHARP_NOSTACK_SAFE
  (jsm_call_safe_stmt `p256_montjscalarmul_lazyadd_mc` ["z";"x";"y"] ["x";"y"] 0)
  (p256_montjscalarmul_lazyadd_mc,P256_MONTJSCALARMUL_LAZYADD_CORE_SAFE);;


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
  [jsm_rel_mul,false,bignum_montmul_p256_tmc,JSM_MUL_SAFE_TH,"H_MUL_SAFE",jsm_rd3;
   jsm_rel_sqr,false,bignum_montsqr_p256_tmc,JSM_SQR_SAFE_TH,"H_SQR_SAFE",jsm_rd2;
   jsm_rel_add,false,bignum_add_p256_tmc,JSM_ADD_SAFE_TH,"H_ADD_SAFE",jsm_rd3;
   jsm_rel_sub,false,bignum_sub_p256_tmc,JSM_SUB_SAFE_TH,"H_SUB_SAFE",jsm_rd3;
   jsm_rel_neg,false,bignum_neg_p256_tmc,JSM_NEG_SAFE_TH,"H_NEG_SAFE",jsm_rd2;
   jsm_rel_half,false,bignum_half_p256_tmc,JSM_HALF_SAFE_TH,"H_HALF_SAFE",jsm_rd2;
   jsm_rel_triple,false,bignum_triple_p256_tmc,JSM_TRIPLE_SAFE_TH,"H_TRIPLE_SAFE",
     jsm_rd2;
   jsm_rel_optneg,false,bignum_optneg_p256_tmc,JSM_OPTNEG_SAFE_TH,"H_OPTNEG_SAFE",
     jsm_rd3;
   jsm_rel_dot,false,p256_montjscalarmul_dot_mc,JSM_DOT_SAFE_TH,"H_DOT_SAFE",
     jsm_rd3 @ map jsm_safe_rd [`RCX`; `R8`];
   jsm_rel_dotsq,false,p256_montjscalarmul_dotsq_mc,JSM_DOTSQ_SAFE_TH,"H_DOTSQ_SAFE",
     jsm_rd3 @ [jsm_safe_rd `RCX`];
   jsm_rel_sqr2dot,false,p256_montjscalarmul_sqr2dot_mc,JSM_SQR2DOT_SAFE_TH,
     "H_SQR2DOT_SAFE",jsm_rd3 @ [jsm_safe_rd `RCX`];
   jsm_rel_sqrplus,false,p256_montjscalarmul_sqrplus_mc,JSM_SQRPLUS_SAFE_TH,
     "H_SQRPLUS_SAFE",jsm_rd3;
   jsm_rel_negsqr,false,p256_montjscalarmul_negsqr_mc,JSM_NEGSQR_SAFE_TH,
     "H_NEGSQR_SAFE",jsm_rd2;
   jsm_rel_lazyadd,false,p256_montjscalarmul_lazyadd_mc,JSM_LAZYADD_SAFE_TH,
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
  let mc = p256_montjscalarmul_routines_mc
  and exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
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

let jsm_reg32 v = mk_pair(mk_var(v,`:int64`),`32`);;

let P256_MONTJSCALARMUL_CONJ_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_conj_depth
    ([mk_pair(`op:int64`,`64`); mk_pair(`om:int64`,`64`)] @
     map jsm_reg32 ["pu"; "pv"; "pk"; "pxc"; "pxq"; "pnq"])
    [mk_pair(`op:int64`,`64`); mk_pair(`om:int64`,`64`)] in
  jsm_safe_of_goal p256_montjscalarmul_conj_goal
    [`op:int64`; `om:int64`; `pu:int64`; `pv:int64`; `pk:int64`; `pxc:int64`;
     `pxq:int64`; `pnq:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC
    [`op:int64`; `om:int64`; `pu:int64`; `pv:int64`; `pk:int64`; `pxc:int64`;
     `pxq:int64`; `pnq:int64`] jsm_conj_depth jsm_field_safe_callees);;

let jsm_st160 = mk_pair(`st:int64`,`160`);;

let P256_MONTJSCALARMUL_DBLTAN_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_dbltan_depth [jsm_st160] [jsm_st160] in
  jsm_safe_of_goal p256_montjscalarmul_dbltan_goal [`st:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`] jsm_dbltan_depth jsm_field_safe_callees);;

let P256_MONTJSCALARMUL_DBL_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_dbl_depth [jsm_st160] [jsm_st160] in
  jsm_safe_of_goal p256_montjscalarmul_dbl_goal [`st:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`] jsm_dbl_depth jsm_field_safe_callees);;

let P256_MONTJSCALARMUL_MADD_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_madd_depth
    [jsm_st160; jsm_reg32 "pxe"; jsm_reg32 "pne"] [jsm_st160] in
  jsm_safe_of_goal p256_montjscalarmul_madd_goal
    [`st:int64`; `pxe:int64`; `pne:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`; `pxe:int64`; `pne:int64`] jsm_madd_depth
    jsm_field_safe_callees);;

let P256_MONTJSCALARMUL_START_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_start_depth
    [jsm_st160; mk_pair(`pe:int64`,`64`); jsm_reg32 "pf"] [jsm_st160] in
  jsm_safe_of_goal p256_montjscalarmul_start_goal
    [`st:int64`; `pe:int64`; `pf:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`; `pe:int64`; `pf:int64`] jsm_start_depth
    jsm_field_safe_callees);;

let P256_MONTJSCALARMUL_END_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_end_depth
    [mk_pair(`res:int64`,`96`); jsm_st160; jsm_reg32 "pf"]
    [mk_pair(`res:int64`,`96`)] in
  jsm_safe_of_goal_priv p256_montjscalarmul_end_goal
    [`res:int64`; `st:int64`; `pf:int64`] [`negm:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`res:int64`; `st:int64`; `pf:int64`] jsm_end_depth
    jsm_field_safe_callees);;

let jsm_rd8 = map jsm_safe_rd [`RDI`; `RSI`; `RDX`; `RCX`; `R8`; `R9`; `R10`; `R11`];;

let jsm_conj_safe_callee =
  [jsm_rel_conj,true,p256_montjscalarmul_routines_mc,P256_MONTJSCALARMUL_CONJ_SAFE,
   "H_CONJ_SAFE",jsm_rd8];;

(* window: the mask (rdx) is a private argument. *)

let P256_MONTJSCALARMUL_WINDOW_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_window_depth
    [jsm_st160; mk_pair(`pe:int64`,`64`)] [jsm_st160] in
  jsm_safe_of_goal_priv
    (subst [`m:int64`,`word_neg(word(bitval b)):int64`]
       (snd(strip_forall p256_montjscalarmul_window_goal)))
    [`st:int64`; `pe:int64`] [`m:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`st:int64`; `pe:int64`] jsm_window_depth
   [jsm_rel_dbltan,true,p256_montjscalarmul_routines_mc,P256_MONTJSCALARMUL_DBLTAN_SAFE,
    "H_DBLTAN_SAFE",[jsm_safe_rd `RDI`];
    jsm_rel_dbl,true,p256_montjscalarmul_routines_mc,P256_MONTJSCALARMUL_DBL_SAFE,
    "H_DBL_SAFE",[jsm_safe_rd `RDI`];
    jsm_rel_madd,true,p256_montjscalarmul_routines_mc,P256_MONTJSCALARMUL_MADD_SAFE,
    "H_MADD_SAFE",jsm_rd3;
    jsm_rel_optneg,false,bignum_optneg_p256_tmc,JSM_OPTNEG_SAFE_TH,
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
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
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

let P256_MONTJSCALARMUL_TRANSPOSEP_SAFE = time prove
 (let rd,wr = jsm_frame_regions 520
    [mk_pair(`src:int64`,`2000`); mk_pair(`dst:int64`,`512`)]
    [mk_pair(`dst:int64`,`512`)] in
  jsm_safe_of_goal p256_montjscalarmul_transposeP_goal
    [`src:int64`; `dst:int64`] rd wr,
  JSM_SAFE_SIMD_TAC [`src:int64`; `dst:int64`] 520);;

let P256_MONTJSCALARMUL_TRANSPOSES_SAFE = time prove
 (let rd,wr = jsm_frame_regions 520
    [mk_pair(`src:int64`,`512`); mk_pair(`dst:int64`,`2000`)]
    [mk_pair(`dst:int64`,`2000`)] in
  jsm_safe_of_goal p256_montjscalarmul_transposeS_goal
    [`src:int64`; `dst:int64`] rd wr,
  JSM_SAFE_SIMD_TAC [`src:int64`; `dst:int64`] 520);;

let P256_MONTJSCALARMUL_SELROWS_SAFE = time prove
 (jsm_safe_of_goal_priv p256_montjscalarmul_selrows_goal
    [`src:int64`; `dst:int64`] [`c8:int256`; `c9:int256`]
    `[src,512; dst,512; stackpointer,8]:(int64#num)list`
    `[dst,512]:(int64#num)list`,
  JSM_SAFE_SIMD_TAC [`src:int64`; `dst:int64`] 0);;

let jsm_tp_callee =
  [jsm_rel_transposeP,true,p256_montjscalarmul_routines_mc,
   P256_MONTJSCALARMUL_TRANSPOSEP_SAFE,"H_TP_SAFE",
   [jsm_safe_rd `RSI`; jsm_safe_rd `RDI`]];;

let P256_MONTJSCALARMUL_PLANES_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_planes_depth
    [mk_pair(`pl:int64`,`2048`); mk_pair(`tab:int64`,`2048`)]
    [mk_pair(`pl:int64`,`2048`)] in
  jsm_safe_of_goal p256_montjscalarmul_planes_goal [`pl:int64`; `tab:int64`] rd wr,
  JSM_SAFE_ROUTINE_TAC [`pl:int64`; `tab:int64`] jsm_planes_depth jsm_tp_callee);;

let jsm_select_callees =
  [jsm_rel_selrows,true,p256_montjscalarmul_routines_mc,
   P256_MONTJSCALARMUL_SELROWS_SAFE,"H_SR_SAFE",
   [jsm_safe_rd `RSI`; jsm_safe_rd `RDI`; `read YMM8 s`; `read YMM9 s`];
   jsm_rel_transposeS,true,p256_montjscalarmul_routines_mc,
   P256_MONTJSCALARMUL_TRANSPOSES_SAFE,"H_TS_SAFE",
   [jsm_safe_rd `RSI`; jsm_safe_rd `RDI`]];;

let P256_MONTJSCALARMUL_SELECT_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_select_depth
    [mk_pair(`out:int64`,`2048`); mk_pair(`pl:int64`,`2048`);
     mk_pair(`pd:int64`,`32`)]
    [mk_pair(`out:int64`,`2048`)] in
  jsm_safe_of_goal p256_montjscalarmul_select_goal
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
  read (memory :> bytes64 stackpointer) s = init_R12 /\
  read RDI s = out /\ read RSI s = word i`;;

let P256_MONTJSCALARMUL_DIGITS_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_digits_depth
    [mk_pair(`out:int64`,`43`); mk_pair(`pu:int64`,`40`)] [mk_pair(`out:int64`,`43`)] in
  jsm_safe_of_goal p256_montjscalarmul_digits_goal [`out:int64`; `pu:int64`] rd wr,
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
  let argv = [`out:int64`; `pu:int64`] in
  let pcoff k = mk_binop `(+):num->num->num` `pc:num`
                 (mk_small_numeral(jsm_rel_digits + k)) in
  CONCRETIZE_F_EVENTS_TAC (jsm_loop_f_events argv jsm_digits_depth `43`) THEN
  REPEAT META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC ([`e:(uarch_event)list`] @ argv @ [`pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC jsm_digits_depth THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `R12`] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `43` (pcoff jsm_loop_digits)
   (pcoff (jsm_jump_digits + 2)) jsm_digits_safe_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN X86_STEPS_TAC exec (1--22) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    JSM_LOOP_COND_TAC 43 THEN JSM_SAFE_BODY_FINISH_TAC 43;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC exec (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* windows: the loop over k windows, each calling window. *)

let jsm_windows_safe_inv = `\i s.
  read RSP s = word_add stackpointer (word 464) /\
  read (memory :> bytes64 (word_add stackpointer (word 504))) s =
  returnaddress /\
  read (memory :> bytes64 (word_add stackpointer (word 496))) s = init_RBX /\
  read (memory :> bytes64 (word_add stackpointer (word 488))) s = init_RBP /\
  read (memory :> bytes64 (word_add stackpointer (word 480))) s = init_R12 /\
  read (memory :> bytes64 (word_add stackpointer (word 472))) s = init_R13 /\
  read R14 s = init_R14 /\ read R15 s = init_R15 /\
  read RBX s = st /\ read RBP s = pa /\ read R12 s = pd /\
  read R13 s = word(k - i)`;;

let P256_MONTJSCALARMUL_WINDOWS_SAFE = time prove
 (let rd,wr = jsm_frame_regions jsm_windows_depth
    [jsm_st160; mk_pair(`pa:int64`,`2048`); mk_pair(`pd:int64`,`32`)]
    [jsm_st160] in
  jsm_safe_of_goal p256_montjscalarmul_windows_goal
    [`st:int64`; `pa:int64`; `pd:int64`; `k:num`] rd wr,
  let exec = P256_MONTJSCALARMUL_ROUTINES_EXEC
  and mc = p256_montjscalarmul_routines_mc in
  let argv = [`st:int64`; `pa:int64`; `pd:int64`; `k:num`] in
  let allowed = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                        `i:num`] in
  let pcoff k = mk_binop `(+):num->num->num` `pc:num`
                 (mk_small_numeral(jsm_rel_windows + k)) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJSCALARMUL_WINDOW_SAFE "H_WIN_SAFE" THEN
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
    X86_STEPS_TAC exec (2--10) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[JSM_WIN_ADDR]) THEN
    SUBGOAL_THEN `val(word (k - 1 - i):int64) = k - 1 - i` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    W(fun (asl,w) ->
      let fevs = filter (fun v -> let n = name_of v in
          String.length n > 5 && String.sub n 0 5 = "f_ev_") (frees w) in
      JSM_SAFE_CALL_TAC (mc,exec) (jsm_rel_window,true,mc)
        [jsm_safe_rd `RDI`; jsm_safe_rd `RSI`; jsm_safe_rd `RDX`]
        (allowed @ fevs) "H_WIN_SAFE" 11) THEN
    X86_STEPS_TAC exec (12--13) THEN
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


(* The table: the statement as for the other routines, with the program fact
   kept in the precondition (public data: the code's own read-only records),
   the regions of the frame it uses (the scale, the table and its
   temporaries), the point and the program. The run: at the loop head the
   fields of the record (located by RBX), at a callee entry the arguments
   normalized, then the callee's safety theorem. *)

let jsm_add_pre extra stmt =
  let fev,body = dest_exists stmt in
  let vs,imp = strip_forall body in
  let ant,ens = dest_imp imp in
  let f,args = strip_comb ens in
  match args with
    [x86tm; pre; post; frame] ->
      let sv,pb = dest_abs pre in
      (* after the code and the RIP, as ENSURES_SEQUENCE_TAC expects *)
      let cs = conjuncts pb in
      let cs' = (match cs with
                   c1::c2::rest -> c1::c2::vsubst [sv,`s:x86state`] extra::rest
                 | _ -> failwith "jsm_add_pre: precondition") in
      let pre' = mk_abs(sv,list_mk_conj cs') in
      mk_exists(fev,list_mk_forall(vs,
        mk_imp(ant,list_mk_comb(f,[x86tm; pre'; post; frame]))))
  | _ -> failwith "jsm_add_pre";;

let p256_montjscalarmul_table_safe_goal =
  let rd,wr = jsm_frame_regions jsm_table_depth
    [mk_pair(`word_add fr (word 128):int64`,`32`);
     mk_pair(`word_add fr (word 320):int64`,`4104`);
     mk_pair(`pt:int64`,`96`); mk_pair(`prog:int64`,`1616`)]
    [mk_pair(`word_add fr (word 128):int64`,`32`);
     mk_pair(`word_add fr (word 320):int64`,`4104`)] in
  jsm_add_pre
   `read (memory :> bytes(prog,1616)) s =
    num_of_bytelist p256_montjscalarmul_tabprog_data`
   (jsm_safe_of_goal p256_montjscalarmul_table_goal
      [`fr:int64`; `pt:int64`; `prog:int64`] rd wr);;

(* The proof in segments of jsm_table_seg records (between loop heads), so
   that each segment's event trace starts afresh
   (ENSURES_EVENTS_SEQUENCE_TAC): the invariant at the loop head of record i
   is the frame of the loop (pushes, RBP = fr, RBX at record i, R12 = 188 -
   i, R13-R15 preserved) and the program fact. *)

let jsm_table_seg = 24;;

let jsm_table_seg_inv i =
  let off = (fun (a,_,_) -> a) (el i jsm_tab_records) in
  let rbx = if off = 0 then `prog:int64` else
    mk_comb(mk_comb(`word_add:int64->int64->int64`,`prog:int64`),
            mk_comb(`word:num->int64`,mk_small_numeral off)) in
  let r12 = mk_comb(`word:num->int64`,mk_small_numeral (188 - i)) in
  subst [rbx,`b:int64`; r12,`c:int64`]
   `\s. read RSP s = word_add stackpointer (word 264) /\
        read (memory :> bytes64 (word_add stackpointer (word 288))) s =
        returnaddress /\
        read (memory :> bytes64 (word_add stackpointer (word 280))) s = init_RBX /\
        read (memory :> bytes64 (word_add stackpointer (word 272))) s = init_RBP /\
        read (memory :> bytes64 (word_add stackpointer (word 264))) s = init_R12 /\
        read RBP s = fr /\ read RBX s = b /\ read R12 s = c /\
        read R13 s = init_R13 /\ read R14 s = init_R14 /\ read R15 s = init_R15 /\
        read (memory :> bytes(prog,1616)) s =
        num_of_bytelist p256_montjscalarmul_tabprog_data`;;

let JSM_TABLE_SAFE_SEG_RUN_TAC exec calls stop_rec =
  let head = mk_comb(`word:num->int64`,
               mk_binop `(+):num->num->num` `pc:num`
                 (mk_small_numeral(jsm_rel_table + jsm_loop_table))) in
  let offs = map (fun (a,_,_) -> a) jsm_tab_records in
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let recidx (asl,w) n =
    let sv = mk_var("s"^string_of_int n,`:x86state`) in
    let r = rand(concl(snd(find (fun (_,th) -> let c = concl th in
              is_eq c && lhand c = mk_comb(`read RBX`,sv)) asl))) in
    let off = if r = `prog:int64` then 0 else dest_small_numeral(rand(rand r)) in
    index off offs in
  let rec loop started (asl,w) =
    let r = ripof (asl,w) in
    if r = `returnaddress:int64` then ALL_TAC (asl,w) else
    let n = jsm_state_num (asl,w) in
    if r = head && started && recidx (asl,w) n = stop_rec then ALL_TAC (asl,w) else
    let tac =
      if r = head then
        JSM_TABREC_TAC (recidx (asl,w) n) THEN X86_STEPS_TAC exec [n+1]
      else match List.filter (fun (r',_) -> r' = r) calls with
          (_,t)::_ -> JSM_TABARGS_TAC THEN t (n+1)
        | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop true) (asl,w) in
  loop false;;

let JSM_TABLE_SAFE_SEG_TAC =
  let mc = p256_montjscalarmul_routines_mc
  and exec = P256_MONTJSCALARMUL_ROUTINES_EXEC in
  let argv = [`fr:int64`; `pt:int64`; `prog:int64`] in
  let frame = jsm_table_depth in
  let callees = jsm_field_safe_callees @ jsm_conj_safe_callee in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let allowed = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`] in
  let calls = map (fun (off,blob,tmc,_,nm,args) ->
      entry off, JSM_SAFE_CALL_TAC (mc,exec) (off,blob,tmc) args allowed nm)
      callees in
  let nrec = length jsm_tab_records in
  let bounds = filter (fun i -> i > 0) (map (fun k -> k * jsm_table_seg)
                 (0--((nrec - 1) / jsm_table_seg))) in
  let segs = length bounds + 1 in
  let fty = itlist (fun v t -> mk_fun_ty (type_of v) t) allowed `:(uarch_event)list` in
  let fargs = argv @ [`pc:num`;
                      subst [mk_small_numeral frame,`n:num`]
                        `word_sub stackpointer (word n):int64`;
                      `returnaddress:int64`] in
  let fev j = list_mk_comb(mk_var("f_ev_seg"^string_of_int j,fty),fargs) in
  let app = `APPEND:(uarch_event)list->(uarch_event)list->(uarch_event)list` in
  let fbody = if segs = 1 then fev 0 else
    end_itlist (fun a b -> mk_comb(mk_comb(app,a),b))
      (map fev (rev(0--(segs-1)))) in
  let head = mk_binop `(+):num->num->num` `pc:num`
               (mk_small_numeral(jsm_rel_table + jsm_loop_table)) in
  (* The events of the earlier segments: their witness is named with the
     prefix f_events_callee (allowed in the event terms of the calls) and its
     equation to their concrete trace is kept reversed during the run, so that
     the trace is not expanded; it is restored for the final discharge. *)
  let front = `f_events_callee_front:(uarch_event)list` in
  let is_fronteq flip th =
    let c = concl th in
    is_eq c && (if flip then rhs c else lhs c) = front in
  let segtac stop_rec =
    ENSURES_INIT_TAC "s0" THEN
    TRY(FIRST_X_ASSUM(X_CHOOSE_THEN front STRIP_ASSUME_TAC o
                      check (is_exists o concl))) THEN
    TRY(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_fronteq false))) THEN
    JSM_TABLE_SAFE_SEG_RUN_TAC exec calls stop_rec THEN
    TRY(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_fronteq true))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    JSM_DISCHARGE_SAFETY_TAC in
  (* split from the end: the last boundary first *)
  let rec build lst =
    (* lst: boundaries still to split, descending; the current goal ends at
       the stop of the boundary after the head of lst (or the return) *)
    match lst with
      [] -> segtac (if segs = 1 then nrec else hd bounds)
    | b::rest ->
        ENSURES_EVENTS_SEQUENCE_TAC head (jsm_table_seg_inv b) THEN
        CONJ_TAC THENL
         [build rest;
          segtac (let later = filter (fun c -> c > b) bounds in
                  if later = [] then nrec else hd later)] in
  MAP_EVERY (fun (_,_,_,th,nm,_) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm)
    callees THEN
  CONCRETIZE_F_EVENTS_TAC (list_mk_abs(allowed,fbody)) THEN
  REPEAT META_EXISTS_TAC THEN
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
  build (rev bounds);;

let P256_MONTJSCALARMUL_TABLE_SAFE = time prove
 (p256_montjscalarmul_table_safe_goal, JSM_TABLE_SAFE_SEG_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main code: no loop, the calls of the routines by their safety         *)
(* theorems (the routines blob is at offset 636 of the trimmed code), the    *)
(* RIP-relative address of the table program folded to word tables.         *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_core_goal =
 `!res scalar point n xyz tables pc stackpointer.
        riprel32_within_bounds tables (pc + 0x17e) /\
        ALL (nonoverlapping (stackpointer,5496))
            [(word pc,13781); (word tables,1616); (res,96); (scalar,32);
             (point,96)] /\
        nonoverlapping (res,96) (word pc,13781)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (p256_montjscalarmul_tmc pc tables) /\
                  read RIP s = word(pc + 0x11) /\
                  read RSP s = word_add stackpointer (word 1072) /\
                  bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,4) s = n /\
                  bignum_triple_from_memory (point,4) s = xyz)
             (\s. read RIP s = word (pc + 0x245) /\
                  !P. P IN group_carrier p256_group /\
                      represents_p256 P xyz
                      ==> represents_p256
                            (group_pow p256_group P n)
                            (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(stackpointer,5496)])`;;

let jsm_full_spec,jsm_public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`1616`]
    ~keep_maychanges:true
    (assoc "p256_montjscalarmul" subroutine_signatures)
    (ASSUME p256_montjscalarmul_core_goal)
    P256_MONTJSCALARMUL_EXEC;;

let JSM_MAIN_SAFE_CALL_TAC allowed args th_name n =
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (SPECL [`pc:num`; `tables:num`] p256_montjscalarmul_tmc,
       P256_MONTJSCALARMUL_EXEC,jsm_blob0 - 4,
       p256_montjscalarmul_routines_mc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral(jsm_blob0 - 4));
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`])
      n THENL
     [EXISTS_E2_TAC(ref allowed); LABEL_TAC th_name safety_th]);;

let JSM_MAIN_SAFE_RUN_TAC =
  let exec = P256_MONTJSCALARMUL_EXEC and rd = jsm_safe_rd in
  let allowed = [`scalar:int64`; `point:int64`; `res:int64`; `tables:num`;
                 `pc:num`; `stackpointer:int64`] in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num`
              (mk_small_numeral(jsm_blob0 - 4 + off))) in
  let calls =
   [entry jsm_rel_digits,
      JSM_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`] "H_DG_SAFE";
    entry jsm_rel_table,
      JSM_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`; rd `RDX`] "H_TB_SAFE";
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
  let lea = `word(pc + 375):int64` and stop = `word(pc + 581):int64` in
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = jsm_state_num (asl,w) in
    let tac =
      if r = lea then X86_STEPS_TAC exec [n+1] THEN JSM_RIPREL_TAC
      else match List.filter (fun (r',_) -> r' = r) calls with
          (_,t)::_ -> t (n+1)
        | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

let P256_MONTJSCALARMUL_SAFE = time prove
 (jsm_full_spec,
  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJSCALARMUL_DIGITS_SAFE "H_DG_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJSCALARMUL_TABLE_SAFE "H_TB_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJSCALARMUL_PLANES_SAFE "H_PL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJSCALARMUL_SELECT_SAFE "H_SE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJSCALARMUL_START_SAFE "H_ST_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJSCALARMUL_WINDOWS_SAFE "H_WS_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJSCALARMUL_END_SAFE "H_EN_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC
   `\(scalar:int64) (point:int64) (res:int64) (tables:num) (pc:num)
     (stackpointer:int64).
      f_ev_main scalar point res tables pc stackpointer:(uarch_event)list` THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst P256_MONTJSCALARMUL_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; JSM_TABPROG_BYTES_LOADED] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  JSM_MAIN_SAFE_RUN_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* The core in general: with the input coordinates reduced, the proof above; *)
(* otherwise the implication of the postcondition holds trivially          *)
(* (represents_p256 includes the bounds) and the core safety theorem gives   *)
(* the termination and the frame.                                            *)
(* ------------------------------------------------------------------------- *)

(* From |- ensures step P Q C to the goal ensures step P' Q' C (the
   implications P' ==> P and Q ==> Q' left as goals). *)

let JSM_ENSURES_WEAKEN_TAC th =
  let ens = concl th in
  let q = rand(rator(concl th)) and p = rand(rator(rator(concl th))) in
  ignore ens;
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC p THEN
    CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]];;

let P256_MONTJSCALARMUL_CORRECT = time prove
 (p256_montjscalarmul_core_goal,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `n:num`; `x:num`; `y:num`;
    `z:num`; `tables:num`; `pc:num`; `stackpointer:int64`] THEN
  ASM_CASES_TAC `x < p_256 /\ y < p_256 /\ z < p_256` THENL
   [DISCH_TAC THEN MATCH_MP_TAC P256_MONTJSCALARMUL_CORRECT_BOUNDED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!P. ~(represents_p256 P (x,y,z))` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[represents_p256] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  GHOST_INTRO_TAC `e0:(uarch_event)list` `read events` THEN
  MP_TAC P256_MONTJSCALARMUL_SAFE THEN
  DISCH_THEN(X_CHOOSE_THEN `fev:int64->int64->int64->num->num->int64->(uarch_event)list`
    (MP_TAC o SPECL [`e0:(uarch_event)list`; `res:int64`; `scalar:int64`;
                     `point:int64`; `tables:num`; `pc:num`; `stackpointer:int64`])) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> JSM_ENSURES_WEAKEN_TAC th) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The subroutine forms (standard and Windows ABI), after V4B's and C4A's    *)
(* tactics (the Windows entry saves rdi, rsi and xmm6-xmm15 and calls the    *)
(* standard entry).                                                          *)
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
   `read(memory :> bytes(read RSI s,8 * 4)) s`;
   `read(memory :> bytes(read RDX s,8 * 4)) s,
    read(memory :> bytes(word_add (read RDX s) (word 32),8 * 4)) s,
    read(memory :> bytes(word_add (read RDX s) (word 64),8 * 4)) s`;
   `tables:num`;
   mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
   `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let JSM_WINDOWS_CORRECT_TAC (wtmc,wexec) (tmc,th) frame (k,off,n1,n2) =
  let subth = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
               (REWRITE_RULE[bignum_triple_from_memory; JSM_TABPROG_BYTES_LOADED] th) in
  REWRITE_TAC[JSM_TABPROG_BYTES_LOADED; fst wexec] THEN
  REPLICATE_TAC 7 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[bignum_triple_from_memory; WORD_RULE
    `word(8 * 4) = word 32 /\ word(16 * 4) = word 64`] THEN
  JSM_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  X86_SUBROUTINE_SIM_TAC (wtmc,wexec,off,tmc,subth)
    (jsm_windows_call_ilist off) n1 THEN
  JSM_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN CONV_TAC WORD_BLAST;;

(* ------------------------------------------------------------------------- *)
(* The standard ABI subroutine, first with the precise SIMD frame that the   *)
(* Windows wrapper needs.                                                    *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_noibt_goal =
 `!res scalar point n xyz tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 382) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5544),5544))
            [(word pc,LENGTH (p256_montjscalarmul_tmc pc tables));
             (word tables,1616); (scalar,32); (point,96)] /\
        ALL (nonoverlapping (res,96))
            [(word pc,LENGTH (p256_montjscalarmul_tmc pc tables));
             (word_sub stackpointer (word 5544),5552)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (p256_montjscalarmul_tmc pc tables) /\
                  read RIP s = word pc /\
                  bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,4) s = n /\
                  bignum_triple_from_memory (point,4) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p256_group /\
                      represents_p256 P xyz
                      ==> represents_p256
                            (group_pow p256_group P n)
                            (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,96);
                     memory :> bytes(word_sub stackpointer (word 5544),5544)])`;;

let P256_MONTJSCALARMUL_NOIBT_SUBROUTINE_LEMMA = time prove
 (jsm_simd_frame 15 p256_montjscalarmul_noibt_goal,
  REWRITE_TAC[JSM_TABPROG_BYTES_LOADED; fst P256_MONTJSCALARMUL_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P256_MONTJSCALARMUL_EXEC
   (REWRITE_RULE[JSM_TABPROG_BYTES_LOADED; fst P256_MONTJSCALARMUL_EXEC]
    P256_MONTJSCALARMUL_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 5544);;

let P256_MONTJSCALARMUL_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 382) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5544),5544))
            [(word pc,LENGTH (p256_montjscalarmul_tmc pc tables));
             (word tables,1616); (scalar,32); (point,96)] /\
        ALL (nonoverlapping (res,96))
            [(word pc,LENGTH (p256_montjscalarmul_tmc pc tables));
             (word_sub stackpointer (word 5544),5552)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (p256_montjscalarmul_tmc pc tables) /\
                  read RIP s = word pc /\
                  bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,4) s = n /\
                  bignum_triple_from_memory (point,4) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p256_group /\
                      represents_p256 P xyz
                      ==> represents_p256
                            (group_pow p256_group P n)
                            (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,96);
                     memory :> bytes(word_sub stackpointer (word 5544),5544)])`,
  JSM_FRAME_WEAKEN_TAC P256_MONTJSCALARMUL_NOIBT_SUBROUTINE_LEMMA);;

(* The IBT form: the mc relates to the trimmed one by the bridge. *)

let P256_MONTJSCALARMUL_MC_BRIDGE = prove
 (`!pc tables. p256_montjscalarmul_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p256_montjscalarmul_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_montjscalarmul_mc; p256_montjscalarmul_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &382:int = &pc + &386`]);;

let LENGTH_P256_MONTJSCALARMUL_MC = prove
 (`!pc tables. LENGTH (p256_montjscalarmul_mc pc tables) = 13785`,
  REWRITE_TAC[P256_MONTJSCALARMUL_MC_BRIDGE; LENGTH_APPEND; LENGTH;
              fst P256_MONTJSCALARMUL_EXEC] THEN ARITH_TAC);;

let P256_MONTJSCALARMUL_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 386) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5544),5544))
            [(word pc,LENGTH (p256_montjscalarmul_mc pc tables));
             (word tables,1616); (scalar,32); (point,96)] /\
        ALL (nonoverlapping (res,96))
            [(word pc,LENGTH (p256_montjscalarmul_mc pc tables));
             (word_sub stackpointer (word 5544),5552)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (p256_montjscalarmul_mc pc tables) /\
                  read RIP s = word pc /\
                  bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,4) s = n /\
                  bignum_triple_from_memory (point,4) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p256_group /\
                      represents_p256 P xyz
                      ==> represents_p256
                            (group_pow p256_group P n)
                            (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,96);
                     memory :> bytes(word_sub stackpointer (word 5544),5544)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMUL_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMUL_MC_BRIDGE)
    (REWRITE_RULE[fst P256_MONTJSCALARMUL_EXEC]
      P256_MONTJSCALARMUL_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the Windows ABI version: the entry saves rdi, rsi and      *)
(* xmm6-xmm15, calls the standard code (at 0xc0 of the trimmed code, padded  *)
(* to the same offset mod 64 as in the standard object) and restores them.  *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_windows_mc,_ =
  define_assert_relocs_from_elf
    "p256_montjscalarmul_windows_mc"
    "x86/p256/p256_montjscalarmul.obj"
    (fun b ADDR -> p256_montjscalarmul_body
       [0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
        0x57;                    (* PUSH (% rdi) *)
        0x56;                    (* PUSH (% rsi) *)
        0x48; 0x81; 0xec; 0xa8; 0x00; 0x00; 0x00;
                                 (* SUB (% rsp) (Imm32 (word 168)) *)
        0x0f; 0x11; 0x34; 0x24;  (* MOVUPS (Memop Word128 (%% (rsp,0))) (%_% xmm6) *)
        0x0f; 0x11; 0x7c; 0x24; 0x10;
                                 (* MOVUPS (Memop Word128 (%% (rsp,16))) (%_% xmm7) *)
        0x44; 0x0f; 0x11; 0x44; 0x24; 0x20;
                                 (* MOVUPS (Memop Word128 (%% (rsp,32))) (%_% xmm8) *)
        0x44; 0x0f; 0x11; 0x4c; 0x24; 0x30;
                                 (* MOVUPS (Memop Word128 (%% (rsp,48))) (%_% xmm9) *)
        0x44; 0x0f; 0x11; 0x54; 0x24; 0x40;
                                 (* MOVUPS (Memop Word128 (%% (rsp,64))) (%_% xmm10) *)
        0x44; 0x0f; 0x11; 0x5c; 0x24; 0x50;
                                 (* MOVUPS (Memop Word128 (%% (rsp,80))) (%_% xmm11) *)
        0x44; 0x0f; 0x11; 0x64; 0x24; 0x60;
                                 (* MOVUPS (Memop Word128 (%% (rsp,96))) (%_% xmm12) *)
        0x44; 0x0f; 0x11; 0x6c; 0x24; 0x70;
                                 (* MOVUPS (Memop Word128 (%% (rsp,112))) (%_% xmm13) *)
        0x44; 0x0f; 0x11; 0xb4; 0x24; 0x80; 0x00; 0x00; 0x00;
                                 (* MOVUPS (Memop Word128 (%% (rsp,128))) (%_% xmm14) *)
        0x44; 0x0f; 0x11; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                                 (* MOVUPS (Memop Word128 (%% (rsp,144))) (%_% xmm15) *)
        0x48; 0x89; 0xcf;        (* MOV (% rdi) (% rcx) *)
        0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
        0x4c; 0x89; 0xc2;        (* MOV (% rdx) (% r8) *)
        0xe8; 0x6a; 0x00; 0x00; 0x00;
                                 (* CALL (Imm32 (word 106)) *)
        0x0f; 0x10; 0x34; 0x24;  (* MOVUPS (%_% xmm6) (Memop Word128 (%% (rsp,0))) *)
        0x0f; 0x10; 0x7c; 0x24; 0x10;
                                 (* MOVUPS (%_% xmm7) (Memop Word128 (%% (rsp,16))) *)
        0x44; 0x0f; 0x10; 0x44; 0x24; 0x20;
                                 (* MOVUPS (%_% xmm8) (Memop Word128 (%% (rsp,32))) *)
        0x44; 0x0f; 0x10; 0x4c; 0x24; 0x30;
                                 (* MOVUPS (%_% xmm9) (Memop Word128 (%% (rsp,48))) *)
        0x44; 0x0f; 0x10; 0x54; 0x24; 0x40;
                                 (* MOVUPS (%_% xmm10) (Memop Word128 (%% (rsp,64))) *)
        0x44; 0x0f; 0x10; 0x5c; 0x24; 0x50;
                                 (* MOVUPS (%_% xmm11) (Memop Word128 (%% (rsp,80))) *)
        0x44; 0x0f; 0x10; 0x64; 0x24; 0x60;
                                 (* MOVUPS (%_% xmm12) (Memop Word128 (%% (rsp,96))) *)
        0x44; 0x0f; 0x10; 0x6c; 0x24; 0x70;
                                 (* MOVUPS (%_% xmm13) (Memop Word128 (%% (rsp,112))) *)
        0x44; 0x0f; 0x10; 0xb4; 0x24; 0x80; 0x00; 0x00; 0x00;
                                 (* MOVUPS (%_% xmm14) (Memop Word128 (%% (rsp,128))) *)
        0x44; 0x0f; 0x10; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                                 (* MOVUPS (%_% xmm15) (Memop Word128 (%% (rsp,144))) *)
        0x48; 0x81; 0xc4; 0xa8; 0x00; 0x00; 0x00;
                                 (* ADD (% rsp) (Imm32 (word 168)) *)
        0x5e;                    (* POP (% rsi) *)
        0x5f;                    (* POP (% rdi) *)
        0xc3;                    (* RET *)
        0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                                 (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
        0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                                 (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
        0x0f; 0x1f; 0x80; 0x00; 0x00; 0x00; 0x00;
                                 (* NOP_N (Memop Doubleword (%% (rax,0))) *)
        0x90;                    (* NOP *)
        0x90;                    (* NOP *)
        0x90;                    (* NOP *)
        0x90]                    (* NOP *)
       b ADDR);;

let p256_montjscalarmul_windows_tmc =
  define_trimmed "p256_montjscalarmul_windows_tmc" p256_montjscalarmul_windows_mc;;

let WINDOWS_P256_MONTJSCALARMUL_EXEC =
  X86_MK_EXEC_RULE p256_montjscalarmul_windows_tmc;;

let P256_MONTJSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 574) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5736),5736))
            [(word pc,LENGTH (p256_montjscalarmul_windows_tmc pc tables));
             (word tables,1616); (scalar,32); (point,96)] /\
        ALL (nonoverlapping (res,96))
            [(word pc,LENGTH (p256_montjscalarmul_windows_tmc pc tables));
             (word_sub stackpointer (word 5736),5744)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p256_montjscalarmul_windows_tmc pc tables) /\
                  read RIP s = word pc /\
                  bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,4) s = n /\
                  bignum_triple_from_memory (point,4) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p256_group /\
                      represents_p256 P xyz
                      ==> represents_p256
                            (group_pow p256_group P n)
                            (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,96);
                     memory :> bytes(word_sub stackpointer (word 5736),5736)])`,
  JSM_WINDOWS_CORRECT_TAC
   (p256_montjscalarmul_windows_tmc,WINDOWS_P256_MONTJSCALARMUL_EXEC)
   (p256_montjscalarmul_tmc,P256_MONTJSCALARMUL_NOIBT_SUBROUTINE_LEMMA)
   5736 (15,0xc0,18,32));;

let P256_MONTJSCALARMUL_WINDOWS_MC_BRIDGE = prove
 (`!pc tables. p256_montjscalarmul_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p256_montjscalarmul_windows_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_montjscalarmul_windows_mc;
              p256_montjscalarmul_windows_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &574:int = &pc + &578`]);;

let LENGTH_P256_MONTJSCALARMUL_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH (p256_montjscalarmul_windows_mc pc tables) = 13977`,
  REWRITE_TAC[P256_MONTJSCALARMUL_WINDOWS_MC_BRIDGE; LENGTH_APPEND;
              LENGTH; fst WINDOWS_P256_MONTJSCALARMUL_EXEC] THEN
  ARITH_TAC);;

let P256_MONTJSCALARMUL_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 578) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5736),5736))
            [(word pc,LENGTH (p256_montjscalarmul_windows_mc pc tables));
             (word tables,1616); (scalar,32); (point,96)] /\
        ALL (nonoverlapping (res,96))
            [(word pc,LENGTH (p256_montjscalarmul_windows_mc pc tables));
             (word_sub stackpointer (word 5736),5744)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p256_montjscalarmul_windows_mc pc tables) /\
                  read RIP s = word pc /\
                  bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,4) s = n /\
                  bignum_triple_from_memory (point,4) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p256_group /\
                      represents_p256 P xyz
                      ==> represents_p256
                            (group_pow p256_group P n)
                            (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,96);
                     memory :> bytes(word_sub stackpointer (word 5736),5736)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMUL_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMUL_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P256_MONTJSCALARMUL_EXEC]
      P256_MONTJSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* The subroutine safety, first with the precise SIMD frame that the Windows *)
(* wrapper needs; the IBT and Windows forms.                                 *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmul_noibt_safe_goal =
 `exists f_events.
    forall e res scalar point tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 382) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5544),5544))
        [word pc,LENGTH (p256_montjscalarmul_tmc pc tables); word tables,1616; scalar,32;
         point,96] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmul_tmc pc tables);
         word_sub stackpointer (word 5544),5552]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) (p256_montjscalarmul_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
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
                      f_events scalar point res tables pc
                      (word_sub stackpointer (word 5544))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,32; point,96; res,96;
                       word_sub stackpointer (word 5544),5552; word tables,1616]
                      [res,96; word_sub stackpointer (word 5544),5544]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 5544),5544)])`;;

let P256_MONTJSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA = time prove
 (jsm_simd_frame 15 p256_montjscalarmul_noibt_safe_goal,
  REWRITE_TAC[JSM_TABPROG_BYTES_LOADED; fst P256_MONTJSCALARMUL_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P256_MONTJSCALARMUL_EXEC
   (REWRITE_RULE[JSM_TABPROG_BYTES_LOADED; fst P256_MONTJSCALARMUL_EXEC]
    P256_MONTJSCALARMUL_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 5544 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P256_MONTJSCALARMUL_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 382) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5544),5544))
        [word pc,LENGTH (p256_montjscalarmul_tmc pc tables); word tables,1616; scalar,32;
         point,96] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmul_tmc pc tables);
         word_sub stackpointer (word 5544),5552]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) (p256_montjscalarmul_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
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
                      f_events scalar point res tables pc
                      (word_sub stackpointer (word 5544))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,32; point,96; res,96;
                       word_sub stackpointer (word 5544),5552; word tables,1616]
                      [res,96; word_sub stackpointer (word 5544),5544]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 5544),5544)])`,
  JSM_FRAME_WEAKEN_SAFE_TAC P256_MONTJSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA);;

let P256_MONTJSCALARMUL_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 386) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5544),5544))
        [word pc,LENGTH (p256_montjscalarmul_mc pc tables); word tables,1616; scalar,32;
         point,96] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmul_mc pc tables);
         word_sub stackpointer (word 5544),5552]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) (p256_montjscalarmul_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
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
                      f_events scalar point res tables pc
                      (word_sub stackpointer (word 5544))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,32; point,96; res,96;
                       word_sub stackpointer (word 5544),5552; word tables,1616]
                      [res,96; word_sub stackpointer (word 5544),5544]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 5544),5544)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMUL_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMUL_MC_BRIDGE)
    (REWRITE_RULE[fst P256_MONTJSCALARMUL_EXEC]
      P256_MONTJSCALARMUL_NOIBT_SUBROUTINE_SAFE)));;

(* Windows: as for correctness, the callee with the precise SIMD frame. *)

let JSM_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,th) frame (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[JSM_TABPROG_BYTES_LOADED; fst P256_MONTJSCALARMUL_EXEC] th)
   "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[JSM_TABPROG_BYTES_LOADED; fst wexec] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  JSM_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `read RDX s`;
       `tables:num`; pcoff; `read RSP s`;
       `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`scalar:int64`; `point:int64`; `res:int64`;
                       `tables:num`; `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  JSM_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let P256_MONTJSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 574) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5736),5736))
        [word pc,LENGTH (p256_montjscalarmul_windows_tmc pc tables); word tables,1616; scalar,32;
         point,96] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmul_windows_tmc pc tables);
         word_sub stackpointer (word 5736),5744]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) (p256_montjscalarmul_windows_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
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
                      f_events scalar point res tables pc
                      (word_sub stackpointer (word 5736))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,32; point,96; res,96;
                       word_sub stackpointer (word 5736),5744; word tables,1616]
                      [res,96; word_sub stackpointer (word 5736),5736]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 5736),5736)])`,
  JSM_WINDOWS_SAFE_TAC
   (p256_montjscalarmul_windows_tmc,WINDOWS_P256_MONTJSCALARMUL_EXEC)
   (p256_montjscalarmul_tmc,P256_MONTJSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA)
   5736 (15,0xc0,18,32));;

let P256_MONTJSCALARMUL_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 578) /\
        ALL (nonoverlapping (word_sub stackpointer (word 5736),5736))
        [word pc,LENGTH (p256_montjscalarmul_windows_mc pc tables); word tables,1616; scalar,32;
         point,96] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmul_windows_mc pc tables);
         word_sub stackpointer (word 5736),5744]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) (p256_montjscalarmul_windows_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables) p256_montjscalarmul_tabprog_data /\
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
                      f_events scalar point res tables pc
                      (word_sub stackpointer (word 5736))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,32; point,96; res,96;
                       word_sub stackpointer (word 5736),5744; word tables,1616]
                      [res,96; word_sub stackpointer (word 5736),5736]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 5736),5736)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMUL_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMUL_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P256_MONTJSCALARMUL_EXEC]
      P256_MONTJSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_SAFE)));;
