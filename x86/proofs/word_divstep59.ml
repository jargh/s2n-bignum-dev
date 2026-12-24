(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* 59 divstep iterations.                                                    *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "Divstep/idivstep.ml";;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "x86/generic/word_divstep59.o";;
 ****)

let word_divstep59_mc = define_assert_from_elf "word_divstep59_mc" "x86/generic/word_divstep59.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x49; 0x89; 0xcd;        (* MOV (% r13) (% rcx) *)
  0x48; 0xd1; 0xfe;        (* SAR (% rsi) (Imm8 (word 1)) *)
  0x4d; 0x89; 0xe0;        (* MOV (% r8) (% r12) *)
  0x49; 0x81; 0xe0; 0xff; 0xff; 0x01; 0x00;
                           (* AND (% r8) (Imm32 (word 131071)) *)
  0x49; 0xc1; 0xe0; 0x06;  (* SHL (% r8) (Imm8 (word 6)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x04; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4398046511104)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x4d; 0x89; 0xe9;        (* MOV (% r9) (% r13) *)
  0x49; 0x81; 0xe1; 0xff; 0xff; 0x01; 0x00;
                           (* AND (% r9) (Imm32 (word 131071)) *)
  0x49; 0xc1; 0xe1; 0x07;  (* SHL (% r9) (Imm8 (word 7)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x40;
                           (* MOV (% rax) (Imm64 (word 4611686018427387904)) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x00; 0x08; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 8796093022208)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x48; 0xc1; 0xfb; 0x2c;  (* SAR (% rbx) (Imm8 (word 44)) *)
  0x49; 0xb9; 0x00; 0x00; 0x00; 0x00; 0x00; 0x10; 0x00; 0x00;
                           (* MOV (% r9) (Imm64 (word 17592186044416)) *)
  0x4d; 0x01; 0xd1;        (* ADD (% r9) (% r10) *)
  0x49; 0xc1; 0xf9; 0x2d;  (* SAR (% r9) (Imm8 (word 45)) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x01;
                           (* MOV (% rax) (Imm32 (word 16777216)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x14;  (* SHL (% rax) (Imm8 (word 20)) *)
  0x48; 0xc1; 0xf8; 0x2d;  (* SAR (% rax) (Imm8 (word 45)) *)
  0x48; 0xc7; 0xc5; 0x00; 0x00; 0x00; 0x02;
                           (* MOV (% rbp) (Imm32 (word 33554432)) *)
  0x4c; 0x01; 0xd5;        (* ADD (% rbp) (% r10) *)
  0x48; 0xc1; 0xe5; 0x13;  (* SHL (% rbp) (Imm8 (word 19)) *)
  0x48; 0xc1; 0xfd; 0x2d;  (* SAR (% rbp) (Imm8 (word 45)) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x4c; 0x0f; 0xaf; 0xe5;  (* IMUL (% r12) (% rbp) *)
  0x4d; 0x0f; 0xaf; 0xe9;  (* IMUL (% r13) (% r9) *)
  0x4d; 0x01; 0xe5;        (* ADD (% r13) (% r12) *)
  0x49; 0xc1; 0xfd; 0x11;  (* SAR (% r13) (Imm8 (word 17)) *)
  0x49; 0x89; 0xcc;        (* MOV (% r12) (% rcx) *)
  0x49; 0xc1; 0xfc; 0x11;  (* SAR (% r12) (Imm8 (word 17)) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x5f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rbp) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x4d; 0x89; 0xe0;        (* MOV (% r8) (% r12) *)
  0x49; 0x81; 0xe0; 0xff; 0xff; 0x01; 0x00;
                           (* AND (% r8) (Imm32 (word 131071)) *)
  0x49; 0xc1; 0xe0; 0x06;  (* SHL (% r8) (Imm8 (word 6)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x04; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4398046511104)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x4d; 0x89; 0xea;        (* MOV (% r10) (% r13) *)
  0x49; 0x81; 0xe2; 0xff; 0xff; 0x01; 0x00;
                           (* AND (% r10) (Imm32 (word 131071)) *)
  0x49; 0xc1; 0xe2; 0x07;  (* SHL (% r10) (Imm8 (word 7)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x40;
                           (* MOV (% rax) (Imm64 (word 4611686018427387904)) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x00; 0x08; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 8796093022208)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x48; 0xc1; 0xfb; 0x2c;  (* SAR (% rbx) (Imm8 (word 44)) *)
  0x49; 0xba; 0x00; 0x00; 0x00; 0x00; 0x00; 0x10; 0x00; 0x00;
                           (* MOV (% r10) (Imm64 (word 17592186044416)) *)
  0x4d; 0x01; 0xca;        (* ADD (% r10) (% r9) *)
  0x49; 0xc1; 0xfa; 0x2d;  (* SAR (% r10) (Imm8 (word 45)) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x01;
                           (* MOV (% rax) (Imm32 (word 16777216)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x14;  (* SHL (% rax) (Imm8 (word 20)) *)
  0x48; 0xc1; 0xf8; 0x2d;  (* SAR (% rax) (Imm8 (word 45)) *)
  0x48; 0xc7; 0xc5; 0x00; 0x00; 0x00; 0x02;
                           (* MOV (% rbp) (Imm32 (word 33554432)) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x48; 0xc1; 0xe5; 0x13;  (* SHL (% rbp) (Imm8 (word 19)) *)
  0x48; 0xc1; 0xfd; 0x2d;  (* SAR (% rbp) (Imm8 (word 45)) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x4c; 0x0f; 0xaf; 0xe5;  (* IMUL (% r12) (% rbp) *)
  0x4d; 0x0f; 0xaf; 0xea;  (* IMUL (% r13) (% r10) *)
  0x4d; 0x01; 0xe5;        (* ADD (% r13) (% r12) *)
  0x49; 0xc1; 0xfd; 0x11;  (* SAR (% r13) (Imm8 (word 17)) *)
  0x49; 0x89; 0xcc;        (* MOV (% r12) (% rcx) *)
  0x49; 0xc1; 0xfc; 0x11;  (* SAR (% r12) (Imm8 (word 17)) *)
  0x48; 0x8b; 0x0f;        (* MOV (% rcx) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x57; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rdi,16))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x47; 0x08;
                           (* IMUL (% rax) (Memop Quadword (%% (rdi,8))) *)
  0x48; 0x0f; 0xaf; 0x5f; 0x18;
                           (* IMUL (% rbx) (Memop Quadword (%% (rdi,24))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x1f;        (* MOV (% rbx) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x57; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rdi,16))) *)
  0x49; 0x0f; 0xaf; 0xd2;  (* IMUL (% rdx) (% r10) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x6f; 0x08;
                           (* IMUL (% rbp) (Memop Quadword (%% (rdi,8))) *)
  0x4c; 0x0f; 0xaf; 0x57; 0x18;
                           (* IMUL (% r10) (Memop Quadword (%% (rdi,24))) *)
  0x4c; 0x01; 0xd5;        (* ADD (% rbp) (% r10) *)
  0x48; 0x89; 0x0f;        (* MOV (Memop Quadword (%% (rdi,0))) (% rcx) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x89; 0x5f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbp) *)
  0x4d; 0x89; 0xe0;        (* MOV (% r8) (% r12) *)
  0x49; 0x81; 0xe0; 0xff; 0xff; 0x01; 0x00;
                           (* AND (% r8) (Imm32 (word 131071)) *)
  0x49; 0xc1; 0xe0; 0x06;  (* SHL (% r8) (Imm8 (word 6)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x04; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4398046511104)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x4d; 0x89; 0xe9;        (* MOV (% r9) (% r13) *)
  0x49; 0x81; 0xe1; 0xff; 0xff; 0x01; 0x00;
                           (* AND (% r9) (Imm32 (word 131071)) *)
  0x49; 0xc1; 0xe1; 0x07;  (* SHL (% r9) (Imm8 (word 7)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x40;
                           (* MOV (% rax) (Imm64 (word 4611686018427387904)) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x00; 0x08; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 8796093022208)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x48; 0xc1; 0xfb; 0x2c;  (* SAR (% rbx) (Imm8 (word 44)) *)
  0x49; 0xb9; 0x00; 0x00; 0x00; 0x00; 0x00; 0x10; 0x00; 0x00;
                           (* MOV (% r9) (Imm64 (word 17592186044416)) *)
  0x4d; 0x01; 0xd1;        (* ADD (% r9) (% r10) *)
  0x49; 0xc1; 0xf9; 0x2d;  (* SAR (% r9) (Imm8 (word 45)) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x01;
                           (* MOV (% rax) (Imm32 (word 16777216)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x14;  (* SHL (% rax) (Imm8 (word 20)) *)
  0x48; 0xc1; 0xf8; 0x2d;  (* SAR (% rax) (Imm8 (word 45)) *)
  0x48; 0xc7; 0xc5; 0x00; 0x00; 0x00; 0x02;
                           (* MOV (% rbp) (Imm32 (word 33554432)) *)
  0x4c; 0x01; 0xd5;        (* ADD (% rbp) (% r10) *)
  0x48; 0xc1; 0xe5; 0x13;  (* SHL (% rbp) (Imm8 (word 19)) *)
  0x48; 0xc1; 0xfd; 0x2d;  (* SAR (% rbp) (Imm8 (word 45)) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x4c; 0x0f; 0xaf; 0xe5;  (* IMUL (% r12) (% rbp) *)
  0x4d; 0x0f; 0xaf; 0xe9;  (* IMUL (% r13) (% r9) *)
  0x4d; 0x01; 0xe5;        (* ADD (% r13) (% r12) *)
  0x49; 0xc1; 0xfd; 0x11;  (* SAR (% r13) (Imm8 (word 17)) *)
  0x49; 0x89; 0xcc;        (* MOV (% r12) (% rcx) *)
  0x49; 0xc1; 0xfc; 0x11;  (* SAR (% r12) (Imm8 (word 17)) *)
  0x48; 0x8b; 0x0f;        (* MOV (% rcx) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x57; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rdi,16))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x47; 0x08;
                           (* IMUL (% rax) (Memop Quadword (%% (rdi,8))) *)
  0x48; 0x0f; 0xaf; 0x5f; 0x18;
                           (* IMUL (% rbx) (Memop Quadword (%% (rdi,24))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x1f;        (* MOV (% rbx) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x57; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rdi,16))) *)
  0x49; 0x0f; 0xaf; 0xd1;  (* IMUL (% rdx) (% r9) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x6f; 0x08;
                           (* IMUL (% rbp) (Memop Quadword (%% (rdi,8))) *)
  0x4c; 0x0f; 0xaf; 0x4f; 0x18;
                           (* IMUL (% r9) (Memop Quadword (%% (rdi,24))) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x48; 0x89; 0x0f;        (* MOV (Memop Quadword (%% (rdi,0))) (% rcx) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x89; 0x5f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbp) *)
  0x4d; 0x89; 0xe0;        (* MOV (% r8) (% r12) *)
  0x49; 0x81; 0xe0; 0xff; 0x00; 0x00; 0x00;
                           (* AND (% r8) (Imm32 (word 255)) *)
  0x49; 0xc1; 0xe0; 0x06;  (* SHL (% r8) (Imm8 (word 6)) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x01;
                           (* MOV (% rax) (Imm32 (word 16777216)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x4d; 0x89; 0xea;        (* MOV (% r10) (% r13) *)
  0x49; 0x81; 0xe2; 0xff; 0x00; 0x00; 0x00;
                           (* AND (% r10) (Imm32 (word 255)) *)
  0x49; 0xc1; 0xe2; 0x07;  (* SHL (% r10) (Imm8 (word 7)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x08; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 34359738368)) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xd1;        (* MOV (% r9) (% r10) *)
  0x49; 0x8d; 0x73; 0x01;  (* LEA (% rsi) (%% (r11,1)) *)
  0xc4; 0xc2; 0xa8; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x49; 0xd1; 0xf9;        (* SAR (% r9) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x49; 0x0f; 0x42; 0xf3;  (* CMOVB (% rsi) (% r11) *)
  0x4d; 0x0f; 0x42; 0xc1;  (* CMOVB (% r8) (% r9) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xc9;        (* SUB (% r9) (% rcx) *)
  0x48; 0x89; 0xf2;        (* MOV (% rdx) (% rsi) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x8d; 0x5e; 0x01;  (* LEA (% r11) (%% (rsi,1)) *)
  0xc4; 0xc2; 0xb0; 0xf5; 0xc8;
                           (* BZHI (% rcx) (% r8) (% r9) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xd1; 0xfa;        (* SAR (% r10) (Imm8 (word 1)) *)
  0x48; 0x39; 0xca;        (* CMP (% rdx) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xde;  (* CMOVB (% r11) (% rsi) *)
  0x4d; 0x0f; 0x42; 0xc2;  (* CMOVB (% r8) (% r10) *)
  0x48; 0x31; 0xd1;        (* XOR (% rcx) (% rdx) *)
  0x49; 0x29; 0xca;        (* SUB (% r10) (% rcx) *)
  0x48; 0xc7; 0xc3; 0x00; 0x00; 0x00; 0x02;
                           (* MOV (% rbx) (Imm32 (word 33554432)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x48; 0xc1; 0xfb; 0x1a;  (* SAR (% rbx) (Imm8 (word 26)) *)
  0x49; 0xc7; 0xc1; 0x00; 0x00; 0x00; 0x04;
                           (* MOV (% r9) (Imm32 (word 67108864)) *)
  0x4d; 0x01; 0xd1;        (* ADD (% r9) (% r10) *)
  0x49; 0xc1; 0xf9; 0x1b;  (* SAR (% r9) (Imm8 (word 27)) *)
  0x48; 0xc7; 0xc0; 0x00; 0x80; 0x00; 0x00;
                           (* MOV (% rax) (Imm32 (word 32768)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x26;  (* SHL (% rax) (Imm8 (word 38)) *)
  0x48; 0xc1; 0xf8; 0x36;  (* SAR (% rax) (Imm8 (word 54)) *)
  0x48; 0xc7; 0xc5; 0x00; 0x00; 0x01; 0x00;
                           (* MOV (% rbp) (Imm32 (word 65536)) *)
  0x4c; 0x01; 0xd5;        (* ADD (% rbp) (% r10) *)
  0x48; 0xc1; 0xe5; 0x25;  (* SHL (% rbp) (Imm8 (word 37)) *)
  0x48; 0xc1; 0xfd; 0x36;  (* SAR (% rbp) (Imm8 (word 54)) *)
  0x48; 0x8b; 0x0f;        (* MOV (% rcx) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x57; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rdi,16))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x47; 0x08;
                           (* IMUL (% rax) (Memop Quadword (%% (rdi,8))) *)
  0x48; 0x0f; 0xaf; 0x5f; 0x18;
                           (* IMUL (% rbx) (Memop Quadword (%% (rdi,24))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x1f;        (* MOV (% rbx) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x57; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rdi,16))) *)
  0x49; 0x0f; 0xaf; 0xd1;  (* IMUL (% rdx) (% r9) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x6f; 0x08;
                           (* IMUL (% rbp) (Memop Quadword (%% (rdi,8))) *)
  0x4c; 0x0f; 0xaf; 0x4f; 0x18;
                           (* IMUL (% r9) (Memop Quadword (%% (rdi,24))) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x48; 0x89; 0x0f;        (* MOV (Memop Quadword (%% (rdi,0))) (% rcx) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x89; 0x5f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbp) *)
  0x4b; 0x8d; 0x44; 0x1b; 0x01;
                           (* LEA (% rax) (%%%% (r11,0,r11,&1)) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let word_divstep59_tmc = define_trimmed "word_divstep59_tmc" word_divstep59_mc;;

let WORD_DIVSTEP59_EXEC = X86_MK_CORE_EXEC_RULE word_divstep59_tmc;;

(* ------------------------------------------------------------------------- *)
(* Some not-very-general lemmas about words.                                 *)
(* ------------------------------------------------------------------------- *)

let IVAL_IWORD_64 = prove
 (`!x. --(&2 pow 63) <= x /\ x < &2 pow 63 ==> ival(iword x:int64) = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  ASM_REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let WORD_ISHR_IWORD = prove
 (`!x k. --(&2 pow 63) <= x /\ x < &2 pow 63
         ==> word_ishr (iword x:int64) k = iword(x div &2 pow k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  ASM_SIMP_TAC[IVAL_IWORD_64]);;

let WORD_ISHR_63_IWORD = prove
 (`!x. --(&2 pow 63) <= x /\ x < &2 pow 63
       ==> word_ishr (iword x:int64) 63 = iword(if x < &0 then -- &1 else &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WORD_ISHR_IWORD] THEN
  AP_TERM_TAC THEN COND_CASES_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THENL
   [EXISTS_TAC `x + (&2:int) pow 63`; EXISTS_TAC `x:int`] THEN
  ASM_INT_ARITH_TAC);;

let VAL_IWORD_MOD_256 = prove
 (`!g e. &0 <= e /\ e < &128
         ==> &(val(iword(&128 * g + e):int64) MOD 256) = &128 * g rem &2 + e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_UNIQUE] THEN
  MP_TAC(SPECL [`g:int`; `&2:int`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `&128 * g + e:int` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
    EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN
    REWRITE_TAC[VAL_IWORD_CONG; DIMINDEX_64] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[int_congruent] THEN EXISTS_TAC `g div &2` THEN
    ASM_INT_ARITH_TAC]);;

(*** The BZHI in a divstep has the source fuv = iword(64 * f), whose low
 *** six bits are zero, and the index grs = iword(128 * g + e) with e = 0
 *** or e = 1, whose bits 7:0 are 128 * (g mod 2) + e. So the index is at
 *** least 64 and the result is fuv when g is odd, and when g is even the
 *** index is 0 or 1 and the result is zero.
 ***)

let WORD_BZHI_PACKED = prove
 (`!f g e. (e = &0 \/ e = &1)
           ==> word_subword (iword(&64 * f):int64)
                            (0,val(iword(&128 * g + e):int64) MOD 256):int64 =
               if g rem &2 = &1 then iword(&64 * f) else word 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`g:int`; `e:int`] VAL_IWORD_MOD_256) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[word_subword; EXP; DIV_1] THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `g:int` INT_REM_2_CASES) THEN
  CONV_TAC INT_REDUCE_CONV THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_VAL_GALOIS; VAL_WORD_0; MOD_1; MOD_0; DIMINDEX_64] THEN
    MATCH_MP_TAC(ARITH_RULE `n MOD 2 = 0 ==> (n MOD 2) MOD 2 EXP 64 = 0`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN
    MP_TAC(ISPEC `&64 * f:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[int_congruent; int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
    EXISTS_TAC `&32 * f + &9223372036854775808 * k:int` THEN
    ASM_INT_ARITH_TAC;
    DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM WORD_VAL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP 64` THEN
    REWRITE_TAC[VAL_BOUND_64; LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
    POP_ASSUM MP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let VAL_IWORD_64F_NZ = prove
 (`!f. f rem &2 = &1 ==> ~(val(iword(&64 * f):int64) = 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bit 0 (iword f:int64)` MP_TAC THENL
   [ASM_REWRITE_TAC[BIT_LSB_IWORD]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[INT_ARITH `&64 * f:int = &2 pow 6 * f`; GSYM WORD_SHL_IWORD] THEN
  REWRITE_TAC[VAL_EQ_0] THEN
  DISCH_THEN(MP_TAC o AP_TERM `bit 6:int64->bool`) THEN
  REWRITE_TAC[BIT_WORD_0;
              WORD_BLAST `!x:int64. bit 6 (word_shl x 6) <=> bit 0 x`]);;

let VAL_IWORD_MINUS1_NOT_LT = prove
 (`!x:int64. ~(val(iword(-- &1):int64) < val x)`,
  GEN_TAC THEN REWRITE_TAC[NOT_LT] THEN
  REWRITE_TAC[IWORD_INT_NEG; GSYM WORD_IWORD; VAL_WORD_NEG_CASES] THEN
  REWRITE_TAC[VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND_64) THEN ARITH_TAC);;

let WORD_XOR_IWORD_SIGNMASK = prove
 (`(!h. word_xor (iword h:int64) (iword(-- &1)) = iword(--h - &1)) /\
   (!h. word_xor (iword h:int64) (iword(&0)) = iword h)`,
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_NEG; GSYM WORD_IWORD] THEN
  SPEC_TAC(`iword h:int64`,`x:int64`) THEN GEN_TAC THEN
  CONV_TAC WORD_BLAST);;

let INT_DIV2_EXACT = prove
 (`(!x. x rem &2 = &0 ==> &2 * x div &2 = x) /\
   (!x y. x rem &2 = &1 /\ y rem &2 = &1
          ==> &2 * (x - y) div &2 = x - y /\ &2 * (x + y) div &2 = x + y)`,
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x - y) rem &2 = &0 /\ (x + y) rem &2 = &0` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM INT_SUB_REM; GSYM INT_ADD_REM] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      STRIP_TAC] THEN
    MP_TAC(SPECL [`x - y:int`; `&2:int`] INT_DIVISION) THEN
    MP_TAC(SPECL [`x + y:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(*** One divstep on words, from c = iword c, fuv = iword(64 * f) and
 *** grs = iword(128 * g + e), where f is odd and e is 0 or 1:
 ***
 ***   mov z, c; sar z, 63; mov h, grs; lea n, [c+1]; bzhi t, fuv, grs;
 ***   neg c; sar h, 1; cmp z, t; cmovc n, c; cmovc fuv, h; xor t, z; sub h, t
 ***
 *** The "cmp" sets the carry flag just when c >= 0 and g is odd (the swap
 *** case), and the new counter, fuv and grs are in n, fuv and h, the new
 *** grs again having the form iword(128 * g' + e'), with e' = 1 iff c < 0.
 ***)

let WORD_PACKED_DIVSTEP = prove
 (`!c f g e.
     --(&2 pow 62) <= c /\ c < &2 pow 62 /\
     f rem &2 = &1 /\ --(&2 pow 57) <= f /\ f < &2 pow 57 /\
     --(&2 pow 56) <= g /\ g < &2 pow 56 /\ (e = &0 \/ e = &1)
     ==> let z = word_ishr (iword c:int64) 63
         and t = word_subword (iword(&64 * f):int64)
                    (0,val(iword(&128 * g + e):int64) MOD 256):int64
         and h = word_ishr (iword(&128 * g + e):int64) 1 in
         (if val z < val t then word_neg(iword c)
          else word_add (iword c) (word 1)):int64 =
         iword(if c >= &0 /\ g rem &2 = &1 then --c else c + &1) /\
         (if val z < val t then h else iword(&64 * f)) =
         iword(&64 * (if c >= &0 /\ g rem &2 = &1 then g else f)) /\
         word_sub h (word_xor t z) =
         iword(&128 * (if c >= &0 /\ g rem &2 = &1 then (g - f) div &2
                       else (g + g rem &2 * f) div &2) +
               (if c < &0 then &1 else &0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[WORD_BZHI_PACKED] THEN
  SUBGOAL_THEN `word_ishr (iword(&128 * g + e):int64) 1 = iword(&64 * g)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) WORD_ISHR_IWORD o lhand o snd) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `e:int` THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_ISHR_63_IWORD o
    find_term (can (term_match [] `word_ishr (iword x:int64) 63`)) o snd) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `c:int < &0` THEN ASM_REWRITE_TAC[] THEN
  DISJ_CASES_TAC(SPEC `g:int` INT_REM_2_CASES) THEN
  ASM_REWRITE_TAC[INT_ARITH `c:int >= &0 <=> ~(c < &0)`] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[VAL_IWORD_MINUS1_NOT_LT] THEN
  REWRITE_TAC[GSYM WORD_IWORD; VAL_WORD_0; LT_REFL] THEN
  ASM_SIMP_TAC[LT_NZ; VAL_IWORD_64F_NZ] THEN
  REWRITE_TAC[WORD_IWORD] THEN
  REWRITE_TAC[WORD_XOR_IWORD_SIGNMASK] THEN
  REWRITE_TAC[GSYM IWORD_INT_ADD; GSYM IWORD_INT_SUB; GSYM IWORD_INT_NEG] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; INT_MUL_LID] THEN
  REWRITE_TAC[INT_ARITH `&128 * x div &2 = &64 * (&2 * x div &2)`] THEN
  ASM_SIMP_TAC[INT_DIV2_EXACT] THEN INT_ARITH_TAC);;

let INT_POW2_MUL_BOUNDS = prove
 (`!k p m:int.
        --(&2 pow k) < m /\ m <= &2 pow k
        ==> --(&2 pow (p + k)) < &2 pow p * m /\
            &2 pow p * m <= &2 pow (p + k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[INT_POW_ADD] THEN
  REWRITE_TAC[INT_ARITH `--(x * y):int = x * --y`] THEN
  SIMP_TAC[INT_LT_LMUL_EQ; INT_LE_LMUL_EQ; INT_LT_POW2] THEN
  ASM_REWRITE_TAC[]);;

let WORD_PACK_IWORD = prove
 (`!x n k c.
        n <= 64
        ==> word_add
             (word_shl (word_and (iword x:int64) (word (2 EXP n - 1))) k)
             (word c) =
            iword(&2 pow k * x rem &2 pow n + &c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD; WORD_SHL_IWORD] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_POW] THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
     `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
  EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN
  REWRITE_TAC[VAL_IWORD_CONG; DIMINDEX_64] THEN
  MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_REWRITE_TAC[]);;

let WORD_ISHR_EXTRACT = prove
 (`!x k h l.
        (x == &2 pow k * h + l) (mod (&2 pow 64)) /\ k <= 63 /\
        --(&2 pow (63 - k)) <= h /\ h < &2 pow (63 - k) /\
        &0 <= l /\ l < &2 pow k
        ==> word_ishr (iword x:int64) k = iword h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `iword x:int64 = iword(&2 pow k * h + l)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[IWORD_EQ; DIMINDEX_64]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2:int) pow 63 = &2 pow k * &2 pow (63 - k)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `k:num` INT_LT_POW2) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&2 pow k * --(&2 pow (63 - k)) <= &2 pow k * h:int /\
    &2 pow k * (h + &1) <= &2 pow k * &2 pow (63 - k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_LE_LMUL_EQ] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_ISHR_IWORD o lhand o snd) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `l:int` THEN
  ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas about packed representations. A batch of n         *)
(* divsteps with the fields at 2^a and 2^b, either (n,a,b) = (17,36,55) or   *)
(* (8,18,28) here, works on the low n bits of f and g, and after i of its    *)
(* divsteps the registers hold                                               *)
(*                                                                           *)
(*   fuv = iword(&64 * divstep_fvec (n,a,b) i (d,f,g))                       *)
(*   grs = iword(divstep_bvec (n,a,b) i (d,f,g))                             *)
(*   c   = iword(divstep_cvec n i (d,f,g))                                   *)
(*                                                                           *)
(* where divstep_bvec is 128 * divstep_gvec plus 0 or 1, the 1 just when     *)
(* the previous divstep had c < 0, and divstep_cvec is (d' - 1) div 2 for    *)
(* the d' after i divsteps (on the low bits, which give the same d').        *)
(* ------------------------------------------------------------------------- *)

let divstep_fvec = define
 `divstep_fvec (n,a,b) i (d,f,g) =
    divstep_f i (d,f rem &2 pow n,g rem &2 pow n) +
    &2 pow (a - i) *
    (divstep_mat i (d,f rem &2 pow n,g rem &2 pow n))$1$1 +
    &2 pow (b - i) *
    (divstep_mat i (d,f rem &2 pow n,g rem &2 pow n))$1$2`;;

let divstep_gvec = define
 `divstep_gvec (n,a,b) i (d,f,g) =
    divstep_g i (d,f rem &2 pow n,g rem &2 pow n) +
    &2 pow (a - i) *
    (divstep_mat i (d,f rem &2 pow n,g rem &2 pow n))$2$1 +
    &2 pow (b - i) *
    (divstep_mat i (d,f rem &2 pow n,g rem &2 pow n))$2$2`;;

let divstep_cvec = define
 `divstep_cvec n i (d,f,g) =
    (divstep_d i (d,f rem &2 pow n,g rem &2 pow n) - &1) div &2`;;

let DIVSTEP_FVEC_PARITY = prove
 (`!n a b i d f g.
        i < a /\ i < b
        ==> divstep_fvec (n,a,b) i (d,f,g) rem &2 =
            divstep_f i (d,f rem &2 pow n,g rem &2 pow n) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_fvec; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x + p * a + q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let DIVSTEP_GVEC_PARITY = prove
 (`!n a b i d f g.
        i < a /\ i < b
        ==> divstep_gvec (n,a,b) i (d,f,g) rem &2 =
            divstep_g i (d,f rem &2 pow n,g rem &2 pow n) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_gvec; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x + p * a + q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let DIVSTEP_FVEC_ODD = prove
 (`!n a b i d f g.
        0 < n /\ i < a /\ i < b /\ f rem &2 = &1
        ==> divstep_fvec (n,a,b) i (d,f,g) rem &2 = &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVSTEP_FVEC_PARITY] THEN
  MATCH_MP_TAC DIVSTEP_F_ODD THEN
  MP_TAC(SPECL [`f:int`; `&2:int`; `n:num`; `1`] INT_REM_REM_POW_MIN) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < n ==> MIN n 1 = 1`; INT_POW_1]);;

let DIVSTEP_CVEC_ODD = prove
 (`!n i d f g.
        d rem &2 = &1
        ==> divstep_d i (d,f rem &2 pow n,g rem &2 pow n) =
            &2 * divstep_cvec n i (d,f,g) + &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_cvec] THEN
  MP_TAC(SPECL [`i:num`; `d:int`; `f rem &2 pow n`; `g rem &2 pow n`]
        DIVSTEP_D_PARITY) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`divstep_d i (d,f rem &2 pow n,g rem &2 pow n)`,`x:int`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x - &1) div &2 = x div &2` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
    MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let DIVSTEP_CVEC = prove
 (`(!n d f g. divstep_cvec n 0 (d,f,g) = (d - &1) div &2) /\
   (!n a b i d f g.
        i < a /\ i < b /\ d rem &2 = &1
        ==> divstep_cvec n (SUC i) (d,f,g) =
            if divstep_cvec n i (d,f,g) >= &0 /\
               divstep_gvec (n,a,b) i (d,f,g) rem &2 = &1
            then --(divstep_cvec n i (d,f,g))
            else divstep_cvec n i (d,f,g) + &1)`,
  CONJ_TAC THENL [REWRITE_TAC[divstep_cvec; DIVSTEP_D]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVSTEP_GVEC_PARITY] THEN
  MP_TAC(SPECL [`n:num`; `SUC i`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_CVEC_ODD) THEN
  ASM_REWRITE_TAC[DIVSTEP_D] THEN
  MP_TAC(SPECL [`n:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_CVEC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN INT_ARITH_TAC);;

let DIVSTEP_FVEC = prove
 (`(!n a b d f g.
        divstep_fvec (n,a,b) 0 (d,f,g) = f rem &2 pow n + &2 pow a) /\
   (!n a b i d f g.
        i < a /\ i < b /\ d rem &2 = &1
        ==> divstep_fvec (n,a,b) (SUC i) (d,f,g) =
            if divstep_cvec n i (d,f,g) >= &0 /\
               divstep_gvec (n,a,b) i (d,f,g) rem &2 = &1
            then divstep_gvec (n,a,b) i (d,f,g)
            else divstep_fvec (n,a,b) i (d,f,g))`,
  CONJ_TAC THENL
   [REWRITE_TAC[divstep_fvec; DIVSTEP_F; divstep_mat] THEN
    SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH; SUB_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DIVSTEP_GVEC_PARITY] THEN
  MP_TAC(SPECL [`n:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_CVEC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec; DIVSTEP_F; divstep_mat] THEN
  ASM_REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < a ==> a - i = (a - SUC i) + 1`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let DIVSTEP_GVEC = prove
 (`(!n a b d f g.
        divstep_gvec (n,a,b) 0 (d,f,g) = g rem &2 pow n + &2 pow b) /\
   (!n a b i d f g.
        i < a /\ i < b /\ d rem &2 = &1
        ==> divstep_gvec (n,a,b) (SUC i) (d,f,g) =
            if divstep_cvec n i (d,f,g) >= &0 /\
               divstep_gvec (n,a,b) i (d,f,g) rem &2 = &1
            then (divstep_gvec (n,a,b) i (d,f,g) -
                  divstep_fvec (n,a,b) i (d,f,g)) div &2
            else (divstep_gvec (n,a,b) i (d,f,g) +
                  divstep_gvec (n,a,b) i (d,f,g) rem &2 *
                  divstep_fvec (n,a,b) i (d,f,g)) div &2)`,
  CONJ_TAC THENL
   [REWRITE_TAC[divstep_gvec; DIVSTEP_G; divstep_mat] THEN
    SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH; SUB_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DIVSTEP_GVEC_PARITY] THEN
  MP_TAC(SPECL [`n:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_CVEC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec; DIVSTEP_G; divstep_mat] THEN
  ASM_REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < a ==> a - i = 1 + (a - SUC i)`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  REWRITE_TAC[INT_ARITH
   `(x + &2 * y + &2 * z) - (x' + &2 * y' + &2 * z'):int =
    (x - x') + &2 * ((y + z) - (y' + z'))`] THEN
  REWRITE_TAC[INT_ARITH
   `(x + &2 * y + &2 * z) + b * (x' + &2 * y' + &2 * z'):int =
    (x + b * x') + &2 * ((y + z) + b * (y' + z'))`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let DIVSTEP_FVEC_BOUNDS,DIVSTEP_GVEC_BOUNDS = (CONJ_PAIR o prove)
 (`(!n a b i d f g.
        i <= a /\ i <= b
        ==> --(&2 pow n + &2 pow a + &2 pow b) <
            divstep_fvec (n,a,b) i (d,f,g) /\
            divstep_fvec (n,a,b) i (d,f,g) < &2 pow n + &2 pow a + &2 pow b) /\
   (!n a b i d f g.
        i <= a /\ i <= b
        ==> --(&2 pow n + &2 pow a + &2 pow b) <
            divstep_gvec (n,a,b) i (d,f,g) /\
            divstep_gvec (n,a,b) i (d,f,g) < &2 pow n + &2 pow a + &2 pow b)`,
  REWRITE_TAC[AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec] THEN
  MAP_EVERY (fun t ->
    STRIP_ASSUME_TAC(CONV_RULE INT_REDUCE_CONV
     (REWRITE_RULE[INT_POW_EQ_0; INT_ABS_POW; INT_ABS_NUM]
       (SPECL [t; `(&2:int) pow n`] INT_DIVISION))))
   [`f:int`; `g:int`] THEN
  ASSUME_TAC(SPEC `n:num` INT_LT_POW2) THEN
  MP_TAC(SPECL [`(&2:int) pow n`; `i:num`; `d:int`; `f rem &2 pow n`;
                `g rem &2 pow n`] DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow n`; `i:num`; `d:int`; `f rem &2 pow n`;
                `g rem &2 pow n`] DIVSTEP_G_BOUNDS) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`i:num`; `(d:int,f rem &2 pow n,g rem &2 pow n)`]
        DIVSTEP_MAT_BOUNDS) THEN
  ABBREV_TAC `M = divstep_mat i (d,f rem &2 pow n,g rem &2 pow n)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (p,t) ->
    MP_TAC(SPECL [`i:num`; p; t] INT_POW2_MUL_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC])
   [`a - i`,`(M:int^2^2)$1$1`; `b - i`,`(M:int^2^2)$1$2`;
    `a - i`,`(M:int^2^2)$2$1`; `b - i`,`(M:int^2^2)$2$2`] THEN
  ASM_SIMP_TAC[SUB_ADD] THEN ASM_INT_ARITH_TAC);;

let DIVSTEP_CVEC_BOUND = prove
 (`!n i d f g.
        d rem &2 = &1
        ==> &2 * abs(divstep_cvec n i (d,f,g)) <= abs(d) + &2 * &i + &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`i:num`; `d:int`; `f rem &2 pow n`; `g rem &2 pow n`]
        DIVSTEP_D_BOUND) THEN
  MP_TAC(SPECL [`n:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_CVEC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let divstep_bvec = define
 `(divstep_bvec (n,a,b) 0 t = &128 * divstep_gvec (n,a,b) 0 t) /\
  (divstep_bvec (n,a,b) (SUC i) t =
     &128 * divstep_gvec (n,a,b) (SUC i) t +
     (if divstep_cvec n i t < &0 then &1 else &0))`;;

let DIVSTEP_BVEC_GVEC = prove
 (`!n a b i t.
        ?e. (e = &0 \/ e = &1) /\
            divstep_bvec (n,a,b) i t = &128 * divstep_gvec (n,a,b) i t + e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[divstep_bvec] THENL
   [EXISTS_TAC `&0:int` THEN REWRITE_TAC[INT_ADD_RID];
    MESON_TAC[]]);;

let DIVSTEP_PACKED_STEP = prove
 (`!n a b i d f g.
     0 < n /\ i < n /\ n <= a /\ n <= b /\
     &2 pow n + &2 pow a + &2 pow b <= &2 pow 56 /\
     abs(d) + &2 * &n + &1 <= &2 pow 63 /\
     d rem &2 = &1 /\ f rem &2 = &1
     ==> let c = iword(divstep_cvec n i (d,f,g)):int64
         and fuv = iword(&64 * divstep_fvec (n,a,b) i (d,f,g)):int64
         and grs = iword(divstep_bvec (n,a,b) i (d,f,g)):int64 in
         let z = word_ishr c 63
         and t = word_subword fuv (0,val grs MOD 256):int64
         and h = word_ishr grs 1 in
         (if val z < val t then word_neg c else word_add c (word 1)) =
         iword(divstep_cvec n (SUC i) (d,f,g)) /\
         (if val z < val t then h else fuv) =
         iword(&64 * divstep_fvec (n,a,b) (SUC i) (d,f,g)) /\
         word_sub h (word_xor t z) =
         iword(divstep_bvec (n,a,b) (SUC i) (d,f,g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `i:num`; `(d:int,f:int,g:int)`]
        DIVSTEP_BVEC_GVEC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `i < a /\ i < b /\ i <= a /\ i <= b` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        (CONJUNCT2 DIVSTEP_CVEC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[divstep_bvec; CONJUNCT2 DIVSTEP_FVEC;
               CONJUNCT2 DIVSTEP_GVEC] THEN
  MP_TAC(SPECL [`divstep_cvec n i (d,f,g)`; `divstep_fvec (n,a,b) i (d,f,g)`;
                `divstep_gvec (n,a,b) i (d,f,g)`; `e:int`]
         WORD_PACKED_DIVSTEP) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  MP_TAC(SPECL [`n:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_CVEC_BOUND) THEN
  MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_FVEC_BOUNDS) THEN
  MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_GVEC_BOUNDS) THEN
  MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `i:num`; `d:int`; `f:int`; `g:int`]
        DIVSTEP_FVEC_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&2 * &i + &2:int <= &2 * &n` MP_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

(*** The packing at the start of each batch, from the copies of f and g ***)

let DIVSTEP_PACK_TAC n kf kg =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[divstep_bvec; CONJUNCT1 DIVSTEP_FVEC; CONJUNCT1 DIVSTEP_GVEC] THEN
  MP_TAC(SPECL [`f:int`; n; `6`; kf] WORD_PACK_IWORD) THEN
  MP_TAC(SPECL [`g:int`; n; `7`; kg] WORD_PACK_IWORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;;

let DIVSTEP_PACK_17 = prove
 (`!d f g.
     word_add (word_shl (word_and (iword f) (word 131071)) 6)
              (word 4398046511104):int64 =
     iword(&64 * divstep_fvec (17,36,55) 0 (d,f,g)) /\
     word_add (word_shl (word_and (iword g) (word 131071)) 7)
              (word 4611686018427387904):int64 =
     iword(divstep_bvec (17,36,55) 0 (d,f,g))`,
  DIVSTEP_PACK_TAC `17` `4398046511104` `4611686018427387904`);;

let DIVSTEP_PACK_8 = prove
 (`!d f g.
     word_add (word_shl (word_and (iword f) (word 255)) 6)
              (word 16777216):int64 =
     iword(&64 * divstep_fvec (8,18,28) 0 (d,f,g)) /\
     word_add (word_shl (word_and (iword g) (word 255)) 7)
              (word 34359738368):int64 =
     iword(divstep_bvec (8,18,28) 0 (d,f,g))`,
  DIVSTEP_PACK_TAC `8` `16777216` `34359738368`);;

let DIVSTEP_CVEC_PACK = prove
 (`!n d f g. d rem &2 = &1 /\ abs(d) < &2 pow 63
             ==> word_ishr (iword d) 1:int64 = iword(divstep_cvec n 0 (d,f,g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT1 DIVSTEP_CVEC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_ISHR_IWORD o lhand o snd) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
  MP_TAC(SPECL [`d:int`; `&2:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(*** Reading the matrix entries from the fields at the end of each batch ***)

let EXTRACT_TAC l w =
  MATCH_MP_TAC WORD_ISHR_EXTRACT THEN EXISTS_TAC l THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  CONJ_TAC THENL
   [REWRITE_TAC[int_congruent] THEN EXISTS_TAC w THEN INT_ARITH_TAC;
    ASM_INT_ARITH_TAC];;

let DIVSTEP_MAT_UNPACK_17 = prove
 (`word_ishr (word_add (word 8796093022208)
                       (iword(&64 * divstep_fvec (17,36,55) 17 (d,f,g)))) 44 =
   iword(divstep_mat 17 (d,f rem &2 pow 17,g rem &2 pow 17)$1$2):int64 /\
   word_ishr (word_add (word 17592186044416)
                       (iword(divstep_bvec (17,36,55) 17 (d,f,g)))) 45 =
   iword(divstep_mat 17 (d,f rem &2 pow 17,g rem &2 pow 17)$2$2):int64 /\
   word_ishr (word_shl (word_add (word 16777216)
               (iword(&64 * divstep_fvec (17,36,55) 17 (d,f,g)))) 20) 45 =
   iword(divstep_mat 17 (d,f rem &2 pow 17,g rem &2 pow 17)$1$1):int64 /\
   word_ishr (word_shl (word_add (word 33554432)
               (iword(divstep_bvec (17,36,55) 17 (d,f,g)))) 19) 45 =
   iword(divstep_mat 17 (d,f rem &2 pow 17,g rem &2 pow 17)$2$1):int64`,
  MP_TAC(SPECL [`17`; `36`; `55`; `17`; `(d:int,f:int,g:int)`]
        DIVSTEP_BVEC_GVEC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD; WORD_SHL_IWORD] THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`17`; `(d:int,f rem &2 pow 17,g rem &2 pow 17)`]
        DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 17`; `17`; `d:int`; `f rem &2 pow 17`;
                `g rem &2 pow 17`] DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 17`; `17`; `d:int`; `f rem &2 pow 17`;
                `g rem &2 pow 17`] DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 17`] INT_REM_POS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 17`] INT_LT_REM) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 17`] INT_REM_POS) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 17`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  ABBREV_TAC `fn = divstep_f 17 (d,f rem &131072,g rem &131072)` THEN
  ABBREV_TAC `gn = divstep_g 17 (d,f rem &131072,g rem &131072)` THEN
  ABBREV_TAC `M = divstep_mat 17 (d,f rem &131072,g rem &131072)` THEN
  REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IMP_IMP]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXTRACT_TAC `&8796093022208 + &64 * (fn:int) + &33554432 * (M:int^2^2)$1$1`
                `&0:int`;
    EXTRACT_TAC `&17592186044416 + &128 * (gn:int) +
                 &67108864 * (M:int^2^2)$2$1 + (e:int)`
                `&0:int`;
    EXTRACT_TAC `&17592186044416 + &67108864 * (fn:int)` `(M:int^2^2)$1$2`;
    EXTRACT_TAC `&17592186044416 + &67108864 * (gn:int) + &524288 * (e:int)`
                `(M:int^2^2)$2$2`]);;

let DIVSTEP_MAT_UNPACK_8 = prove
 (`word_ishr (word_add (word 33554432)
                       (iword(&64 * divstep_fvec (8,18,28) 8 (d,f,g)))) 26 =
   iword(divstep_mat 8 (d,f rem &2 pow 8,g rem &2 pow 8)$1$2):int64 /\
   word_ishr (word_add (word 67108864)
                       (iword(divstep_bvec (8,18,28) 8 (d,f,g)))) 27 =
   iword(divstep_mat 8 (d,f rem &2 pow 8,g rem &2 pow 8)$2$2):int64 /\
   word_ishr (word_shl (word_add (word 32768)
               (iword(&64 * divstep_fvec (8,18,28) 8 (d,f,g)))) 38) 54 =
   iword(divstep_mat 8 (d,f rem &2 pow 8,g rem &2 pow 8)$1$1):int64 /\
   word_ishr (word_shl (word_add (word 65536)
               (iword(divstep_bvec (8,18,28) 8 (d,f,g)))) 37) 54 =
   iword(divstep_mat 8 (d,f rem &2 pow 8,g rem &2 pow 8)$2$1):int64`,
  MP_TAC(SPECL [`8`; `18`; `28`; `8`; `(d:int,f:int,g:int)`]
        DIVSTEP_BVEC_GVEC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD; WORD_SHL_IWORD] THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`8`; `(d:int,f rem &2 pow 8,g rem &2 pow 8)`]
        DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 8`; `8`; `d:int`; `f rem &2 pow 8`;
                `g rem &2 pow 8`] DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 8`; `8`; `d:int`; `f rem &2 pow 8`;
                `g rem &2 pow 8`] DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 8`] INT_REM_POS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 8`] INT_LT_REM) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 8`] INT_REM_POS) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 8`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  ABBREV_TAC `fn = divstep_f 8 (d,f rem &256,g rem &256)` THEN
  ABBREV_TAC `gn = divstep_g 8 (d,f rem &256,g rem &256)` THEN
  ABBREV_TAC `M = divstep_mat 8 (d,f rem &256,g rem &256)` THEN
  REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IMP_IMP]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXTRACT_TAC `&33554432 + &64 * (fn:int) + &65536 * (M:int^2^2)$1$1`
                `&0:int`;
    EXTRACT_TAC `&67108864 + &128 * (gn:int) +
                 &131072 * (M:int^2^2)$2$1 + (e:int)`
                `&0:int`;
    EXTRACT_TAC `&9007199254740992 + &17592186044416 * (fn:int)`
                `(M:int^2^2)$1$2`;
    EXTRACT_TAC `&9007199254740992 + &17592186044416 * (gn:int) +
                 &137438953472 * (e:int)`
                `(M:int^2^2)$2$2`]);;

(*** The final d = 2 * c + 1, and chaining the batches together ***)

let WORD_DIVSTEP_D_RECOVER = prove
 (`!n d f g.
        d rem &2 = &1
        ==> word_add
              (iword((divstep_d n (d,f,g) - &1) div &2))
              (word(1 * val(iword((divstep_d n (d,f,g) - &1) div &2):int64) +
                    1)):int64 =
            iword(divstep_d n (d,f,g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_D_PARITY) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`divstep_d n (d,f,g)`,`x:int`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x = &2 * (x - &1) div &2 + &1` MP_TAC THENL
   [MP_TAC(SPECL [`x - &1:int`; `&2:int`] INT_DIVISION) THEN
    MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    SUBGOAL_THEN `(x - &1) rem &2 = &0` (fun th -> REWRITE_TAC[th]) THENL
     [ONCE_REWRITE_TAC[GSYM INT_SUB_REM] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_REDUCE_CONV;
      INT_ARITH_TAC];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])] THEN
  SPEC_TAC(`(x - &1) div &2`,`y:int`) THEN GEN_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; WORD_ADD; WORD_VAL] THEN
  REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_MUL; GSYM WORD_IWORD] THEN
  CONV_TAC WORD_RULE);;

let DIVSTEP_LINK = prove
 (`!m n k t d' f' g'.
        divstep_d k t = d' /\
        (divstep_f k t == f') (mod (&2 pow m)) /\
        (divstep_g k t == g') (mod (&2 pow m)) /\ n <= m
        ==> divstep_d (n + k) t = divstep_d n (d',f',g') /\
            divstep_mat (n + k) t =
            imat_mul (divstep_mat n (d',f',g')) (divstep_mat k t) /\
            (divstep_f (n + k) t == divstep_f n (d',f',g'))
            (mod (&2 pow (m - n))) /\
            (divstep_g (n + k) t == divstep_g n (d',f',g'))
            (mod (&2 pow (m - n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[DIVSTEP_DFG_ADD; DIVSTEP_MAT_ADD] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `d':int`; `divstep_f k t`; `divstep_g k t`;
                `f':int`; `g':int`; `n:num`] DIVSTEP_CONGRUENCE) THEN
  ASM_SIMP_TAC[]);;

let DIVSTEP_LINK2 = prove
 (`!m m' n k t d' f' g' d'' f'' g''.
        divstep_d k t = d' /\
        (divstep_f k t == f') (mod (&2 pow m)) /\
        (divstep_g k t == g') (mod (&2 pow m)) /\
        divstep_d n (d',f',g') = d'' /\
        (divstep_f n (d',f',g') == f'') (mod (&2 pow m')) /\
        (divstep_g n (d',f',g') == g'') (mod (&2 pow m')) /\
        n <= m /\ m - n <= m'
        ==> divstep_d (n + k) t = d'' /\
            (divstep_f (n + k) t == f'') (mod (&2 pow (m - n))) /\
            (divstep_g (n + k) t == g'') (mod (&2 pow (m - n))) /\
            divstep_mat (n + k) t =
            imat_mul (divstep_mat n (d',f',g')) (divstep_mat k t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `k:num`; `t:int#int#int`;
                `d':int`; `f':int`; `g':int`] DIVSTEP_LINK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&2:int) pow (m - n) divides &2 pow m'` MP_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Tactics for a packed divstep and for the hand-overs between batches.      *)
(* ------------------------------------------------------------------------- *)

let PACKED_DIVSTEP_TAC (n,a,b) i s =
  let k = mk_small_numeral(i-1) in
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (s--(s+11)) THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
   (SPECL [n; a; b; k; `d:int`; `f:int`; `g:int`] DIVSTEP_PACKED_STEP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
     [CONV_RULE(ONCE_DEPTH_CONV NUM_SUC_CONV) th]))];;

let RENAME_DFG_TAC creg d0 f0 g0 =
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
  SPEC_TAC(`f:int`,f0) THEN
  SPEC_TAC(`g:int`,g0) THEN
  SPEC_TAC(`d:int`,d0) THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (subst [creg,`RSI`]
     `read RSI s = iword((a - &1) div &2) ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (`read R12 s = iword a ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (`read R13 s = iword a ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th));;

let BATCH_START_TAC creg n packth =
  RULE_ASSUM_TAC(REWRITE_RULE[packth]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC (subst [n,`n:num`]
     `iword(divstep_cvec n 0 (d,f,g)):int64`) o
    MATCH_MP(MESON[] (subst [creg,`RSI`]
     `read RSI s = a ==> !x. a = x ==> read RSI s = x`))) THEN
  ANTS_TAC THENL [REWRITE_TAC[CONJUNCT1 DIVSTEP_CVEC]; DISCH_TAC];;

let BATCH_EXTRACT_TAC unpackth =
  RULE_ASSUM_TAC(REWRITE_RULE[unpackth]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; DIVSTEP_D_MOD; ARITH_LE; ARITH_LT]);;

let BATCH_END_TAC creg n m oldb newb x0 y0 z0 =
  RULE_ASSUM_TAC(REWRITE_RULE[word_ishr]) THEN
  SUBGOAL_THEN
   (subst [n,`n:num`; newb,`b:int`]
     `abs(divstep_d n (d,f,g)) < b /\ divstep_d n (d,f,g) rem &2 = &1`)
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVSTEP_D_PARITY] THEN
    MP_TAC(SPECL [n; `d:int`; `f:int`; `g:int`] DIVSTEP_D_BOUND) THEN
    UNDISCH_TAC (subst [oldb,`b:int`] `abs(d:int) < b`) THEN CONV_TAC INT_ARITH;
    ALL_TAC] THEN
  RENAME_DFG_TAC creg x0 y0 z0 THEN
  SUBGOAL_THEN
   (subst [n,`n:num`; m,`m:num`; x0,`x0:int`; y0,`y0:int`; z0,`z0:int`]
     `(divstep_f n (x0,y0,z0) == f) (mod (&2 pow m)) /\
      (divstep_g n (x0,y0,z0) == g) (mod (&2 pow m))`)
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [x0; y0; z0; n] DIVSTEP_MAT) THEN
    ASM_SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul;
                 DIMINDEX_2; LAMBDA_BETA; ISUM_2] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN
    REWRITE_TAC[GSYM IWORD_INT_ADD; GSYM IWORD_INT_MUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (SUBST1_TAC o MATCH_MP
       (INT_ARITH `m * f + n * g:int = x ==> f * m + g * n = x`))
     (SUBST1_TAC o MATCH_MP
       (INT_ARITH `m * f + n * g:int = x ==> g * n + f * m = x`))) THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_CONG_DIV THEN
    REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; GSYM INT_POW_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REWRITE_RULE[DIMINDEX_64]
     (INST_TYPE [`:64`,`:N`] IVAL_IWORD_CONG)];
    ALL_TAC] THEN
  SUBGOAL_THEN `f rem &2 = &1` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     (subst [n,`n:num`; x0,`x0:int`; y0,`y0:int`; z0,`z0:int`]
       `divstep_f n (x0,y0,z0) rem &2`) THEN
    REWRITE_TAC[INT_REM_EQ] THEN ASM_SIMP_TAC[DIVSTEP_F_ODD] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(d:int == f) (mod p) ==> q pow 1 divides p ==> (f == d) (mod q)`)) THEN
    MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The overall correctness proof.                                            *)
(* ------------------------------------------------------------------------- *)

let WORD_DIVSTEP59_CORRECT = prove
 (`!m d f g pc.
   nonoverlapping (word pc,0xd1b) (m,32)
   ==> ensures x86
        (\s. bytes_loaded s (word pc) (BUTLAST word_divstep59_tmc) /\
             read RIP s = word(pc + 0x6) /\
             C_ARGUMENTS [m; d; f; g] s)
        (\s. read RIP s = word(pc + 0xd14) /\
             (ival d rem &2 = &1 /\
              ival f rem &2 = &1 /\
              abs(ival d) < &2 pow 62
          ==> C_RETURN s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
              let M = divstep_mat 59 (ival d,ival f,ival g) in
              read (memory :> bytes64(m)) s = iword(M$1$1) /\
              read (memory :> bytes64(word_add m (word 8))) s = iword(M$1$2) /\
              read (memory :> bytes64(word_add m (word 16))) s = iword(M$2$1) /\
              read (memory :> bytes64(word_add m (word 24))) s = iword(M$2$2)))
          (MAYCHANGE [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP;
                      R8; R9; R10; R11; R12; R13] ,,
           MAYCHANGE [memory :> bytes(m,32)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  X_GEN_TAC `m:int64` THEN
  MAP_EVERY
    (fun t -> GEN_REWRITE_TAC I [FORALL_IVAL_GEN] THEN
              X_GEN_TAC t THEN STRIP_TAC)
    [`d:int`; `f:int`; `g:int`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]) THEN
  X_GEN_TAC `pc:num` THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN

  (*** Globalize the odd(d), odd(f) and |d| < 2^62 assumption ***)

  ASM_CASES_TAC `d rem &2 = &1 /\ f rem &2 = &1 /\ abs(d:int) < &2 pow 62` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    X86_QUICKSIM_TAC WORD_DIVSTEP59_EXEC [`read RDI s = x`] (1--905)] THEN

  (*** The conversion of d to c = (d - 1) / 2 and the first packing ***)

  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (1--13) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_PACK_17]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 17 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read RSI s = a ==> !x. a = x ==> read RSI s = x`)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DIVSTEP_CVEC_PACK THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    DISCH_TAC] THEN

  (*** The first batch of 17 divsteps, the unpacking and the update ***)

  MAP_EVERY (fun i -> PACKED_DIVSTEP_TAC (`17`,`36`,`55`) i (12*i+2))
            (1--17) THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (218--231) THEN
  BATCH_EXTRACT_TAC DIVSTEP_MAT_UNPACK_17 THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (232--246) THEN
  BATCH_END_TAC `R11` `17` `47` `(&2:int) pow 62` `(&2:int) pow 62 + &34`
    `d0:int` `f0:int` `g0:int` THEN

  (*** The second batch of 17 divsteps, then the first matrix product ***)

  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (247--256) THEN
  BATCH_START_TAC `R11` `17` DIVSTEP_PACK_17 THEN
  MAP_EVERY (fun i -> PACKED_DIVSTEP_TAC (`17`,`36`,`55`) i (12*i+245))
            (1--17) THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (461--474) THEN
  BATCH_EXTRACT_TAC DIVSTEP_MAT_UNPACK_17 THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (475--505) THEN
  BATCH_END_TAC `RSI` `17` `47` `(&2:int) pow 62 + &34` `(&2:int) pow 62 + &68`
    `d1:int` `f1:int` `g1:int` THEN

  (*** The third batch of 17 divsteps, then the second matrix product ***)

  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (506--515) THEN
  BATCH_START_TAC `RSI` `17` DIVSTEP_PACK_17 THEN
  MAP_EVERY (fun i -> PACKED_DIVSTEP_TAC (`17`,`36`,`55`) i (12*i+504))
            (1--17) THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (720--733) THEN
  BATCH_EXTRACT_TAC DIVSTEP_MAT_UNPACK_17 THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (734--764) THEN
  BATCH_END_TAC `R11` `17` `47` `(&2:int) pow 62 + &68` `(&2:int) pow 62 + &102`
    `d2:int` `f2:int` `g2:int` THEN

  (*** The final batch of 8 divsteps, matrix product and recovery of d ***)

  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (765--774) THEN
  BATCH_START_TAC `R11` `8` DIVSTEP_PACK_8 THEN
  MAP_EVERY (fun i -> PACKED_DIVSTEP_TAC (`8`,`18`,`28`) i (12*i+763))
            (1--8) THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (871--884) THEN
  BATCH_EXTRACT_TAC DIVSTEP_MAT_UNPACK_8 THEN
  X86_STEPS_TAC WORD_DIVSTEP59_EXEC (885--905) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s905" THEN
  ASM_SIMP_TAC[WORD_DIVSTEP_D_RECOVER] THEN

  (*** The ending mathematics ***)

  SUBGOAL_THEN
   `divstep_d 59 (d0,f0,g0) = divstep_d 8 (d,f,g) /\
    divstep_mat 59 (d0,f0,g0) =
    imat_mul (divstep_mat 8 (d,f,g))
     (imat_mul (divstep_mat 17 (d2,f2,g2))
       (imat_mul (divstep_mat 17 (d1,f1,g1)) (divstep_mat 17 (d0,f0,g0))))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(SPECL [`47`; `47`; `17`; `17`; `(d0:int,f0:int,g0:int)`;
                  `d1:int`; `f1:int`; `g1:int`; `d2:int`; `f2:int`; `g2:int`]
                 DIVSTEP_LINK2) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`30`; `47`; `17`; `34`; `(d0:int,f0:int,g0:int)`;
                  `d2:int`; `f2:int`; `g2:int`; `d:int`; `f:int`; `g:int`]
                 DIVSTEP_LINK2) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`13`; `8`; `51`; `(d0:int,f0:int,g0:int)`;
                  `d:int`; `f:int`; `g:int`] DIVSTEP_LINK) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD] THEN
    REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[imat_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; ISUM_2] THEN
    INT_ARITH_TAC]);;

let WORD_DIVSTEP59_NOIBT_SUBROUTINE_CORRECT = prove
 (`!m d f g pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word 32),40) (m,32) /\
     ALL (nonoverlapping (word pc,LENGTH word_divstep59_tmc))
         [(word_sub stackpointer (word 32),32); (m,32)]
   ==> ensures x86
        (\s. bytes_loaded s (word pc) word_divstep59_tmc /\
             read RIP s = word pc /\
             read RSP s = stackpointer /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             C_ARGUMENTS [m; d; f; g] s)
        (\s. read RIP s = returnaddress /\
             read RSP s = word_add stackpointer (word 8) /\
             (ival d rem &2 = &1 /\
              ival f rem &2 = &1 /\
              abs(ival d) < &2 pow 62 ==>
              C_RETURN s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
              let M = divstep_mat 59 (ival d,ival f,ival g) in
              read (memory :> bytes64(m)) s = iword(M$1$1) /\
              read (memory :> bytes64(word_add m (word 8))) s = iword(M$1$2) /\
              read (memory :> bytes64(word_add m (word 16))) s = iword(M$2$1) /\
              read (memory :> bytes64(word_add m (word 24))) s = iword(M$2$2)))
        (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(m,32);
                   memory :> bytes(word_sub stackpointer (word 32),32)])`,
   X86_PROMOTE_RETURN_STACK_TAC word_divstep59_tmc WORD_DIVSTEP59_CORRECT
    `[RBX; RBP; R12; R13]` 32);;

let WORD_DIVSTEP59_SUBROUTINE_CORRECT = prove
 (`!m d f g pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word 32),40) (m,32) /\
     ALL (nonoverlapping (word pc,LENGTH word_divstep59_mc))
         [(word_sub stackpointer (word 32),32); (m,32)]
   ==> ensures x86
        (\s. bytes_loaded s (word pc) word_divstep59_mc /\
             read RIP s = word pc /\
             read RSP s = stackpointer /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             C_ARGUMENTS [m; d; f; g] s)
        (\s. read RIP s = returnaddress /\
             read RSP s = word_add stackpointer (word 8) /\
             (ival d rem &2 = &1 /\
              ival f rem &2 = &1 /\
              abs(ival d) < &2 pow 62 ==>
              C_RETURN s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
              let M = divstep_mat 59 (ival d,ival f,ival g) in
              read (memory :> bytes64(m)) s = iword(M$1$1) /\
              read (memory :> bytes64(word_add m (word 8))) s = iword(M$1$2) /\
              read (memory :> bytes64(word_add m (word 16))) s = iword(M$2$1) /\
              read (memory :> bytes64(word_add m (word 24))) s = iword(M$2$2)))
        (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(m,32);
                   memory :> bytes(word_sub stackpointer (word 32),32)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE WORD_DIVSTEP59_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let word_divstep59_windows_mc = define_from_elf "word_divstep59_windows_mc"
      "x86/generic/word_divstep59.obj";;

let word_divstep59_windows_tmc = define_trimmed "word_divstep59_windows_tmc" word_divstep59_windows_mc;;

let WORD_DIVSTEP59_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!m d f g pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word 48),56) (m,32) /\
     ALL (nonoverlapping (word pc,LENGTH word_divstep59_windows_tmc))
         [(word_sub stackpointer (word 48),48); (m,32)]
   ==> ensures x86
        (\s. bytes_loaded s (word pc) word_divstep59_windows_tmc /\
             read RIP s = word pc /\
             read RSP s = stackpointer /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             WINDOWS_C_ARGUMENTS [m; d; f; g] s)
        (\s. read RIP s = returnaddress /\
             read RSP s = word_add stackpointer (word 8) /\
             (ival d rem &2 = &1 /\
              ival f rem &2 = &1 /\
              abs(ival d) < &2 pow 62 ==>
              C_RETURN s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
              let M = divstep_mat 59 (ival d,ival f,ival g) in
              read (memory :> bytes64(m)) s = iword(M$1$1) /\
              read (memory :> bytes64(word_add m (word 8))) s = iword(M$1$2) /\
              read (memory :> bytes64(word_add m (word 16))) s = iword(M$2$1) /\
              read (memory :> bytes64(word_add m (word 24))) s = iword(M$2$2)))
        (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(m,32);
                   memory :> bytes(word_sub stackpointer (word 48),48)])`,
   WINDOWS_X86_WRAP_STACK_TAC
    word_divstep59_windows_tmc word_divstep59_tmc
    WORD_DIVSTEP59_CORRECT
    `[RBX; RBP; R12; R13]` 32);;

let WORD_DIVSTEP59_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!m d f g pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word 48),56) (m,32) /\
     ALL (nonoverlapping (word pc,LENGTH word_divstep59_windows_mc))
         [(word_sub stackpointer (word 48),48); (m,32)]
   ==> ensures x86
        (\s. bytes_loaded s (word pc) word_divstep59_windows_mc /\
             read RIP s = word pc /\
             read RSP s = stackpointer /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             WINDOWS_C_ARGUMENTS [m; d; f; g] s)
        (\s. read RIP s = returnaddress /\
             read RSP s = word_add stackpointer (word 8) /\
             (ival d rem &2 = &1 /\
              ival f rem &2 = &1 /\
              abs(ival d) < &2 pow 62 ==>
              C_RETURN s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
              let M = divstep_mat 59 (ival d,ival f,ival g) in
              read (memory :> bytes64(m)) s = iword(M$1$1) /\
              read (memory :> bytes64(word_add m (word 8))) s = iword(M$1$2) /\
              read (memory :> bytes64(word_add m (word 16))) s = iword(M$2$1) /\
              read (memory :> bytes64(word_add m (word 24))) s = iword(M$2$2)))
        (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(m,32);
                   memory :> bytes(word_sub stackpointer (word 48),48)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE WORD_DIVSTEP59_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;
