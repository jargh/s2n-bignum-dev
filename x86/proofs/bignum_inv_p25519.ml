(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Inversion modulo p_25519, the field characteristic for curve25519.        *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "Divstep/divstep_bounds.ml";;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "x86/curve25519/bignum_inv_p25519.o";;
 ****)

let bignum_inv_p25519_mc = define_assert_from_elf "bignum_inv_p25519_mc" "x86/curve25519/bignum_inv_p25519.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xd0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 208)) *)
  0x48; 0x89; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rdi) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x8d; 0x48; 0xed;  (* LEA (% rcx) (%% (rax,18446744073709551597)) *)
  0x48; 0xf7; 0xd0;        (* NOT (% rax) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x0f; 0xba; 0xf0; 0x3f;
                           (* BTR (% rax) (Imm8 (word 63)) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x49; 0x0f; 0xba; 0xe9; 0x3f;
                           (* BTS (% r9) (Imm8 (word 63)) *)
  0x4c; 0x11; 0xd0;        (* ADC (% rax) (% r10) *)
  0x48; 0x6b; 0xc0; 0x13;  (* IMUL3 (% rax) (% rax,Imm8 (word 19)) *)
  0x48; 0x01; 0xc2;        (* ADD (% rdx) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x4d; 0x11; 0xd0;        (* ADC (% r8) (% r10) *)
  0x4d; 0x11; 0xd1;        (* ADC (% r9) (% r10) *)
  0xb8; 0x13; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 19)) *)
  0x49; 0x0f; 0x42; 0xc2;  (* CMOVB (% rax) (% r10) *)
  0x48; 0x29; 0xc2;        (* SUB (% rdx) (% rax) *)
  0x4c; 0x19; 0xd1;        (* SBB (% rcx) (% r10) *)
  0x4d; 0x19; 0xd0;        (* SBB (% r8) (% r10) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0x0f; 0xba; 0xf1; 0x3f;
                           (* BTR (% r9) (Imm8 (word 63)) *)
  0x48; 0x89; 0x54; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rdx) *)
  0x48; 0x89; 0x4c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rcx) *)
  0x4c; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r9) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rax) *)
  0x48; 0xb8; 0x99; 0x20; 0x02; 0x75; 0x23; 0x9e; 0xf9; 0xa0;
                           (* MOV (% rax) (Imm64 (word 11599476190393540761)) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x48; 0xb8; 0x95; 0x25; 0x13; 0x1d; 0x3f; 0x8f; 0xc6; 0xa8;
                           (* MOV (% rax) (Imm64 (word 12161565344994108821)) *)
  0x48; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rax) *)
  0x48; 0xb8; 0x42; 0x52; 0xac; 0x05; 0x38; 0x89; 0x6c; 0x6c;
                           (* MOV (% rax) (Imm64 (word 7812770327287321154)) *)
  0x48; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rax) *)
  0x48; 0xb8; 0x15; 0x06; 0x77; 0x41; 0xb2; 0x08; 0x65; 0x27;
                           (* MOV (% rax) (Imm64 (word 2838684701822486037)) *)
  0x48; 0x89; 0x44; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rax) *)
  0x48; 0xc7; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00; 0x0a; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (Imm32 (word 10)) *)
  0x48; 0xc7; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (Imm32 (word 1)) *)
  0xe9; 0x07; 0x04; 0x00; 0x00;
                           (* JMP (Imm32 (word 1031)) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x49; 0xc1; 0xf9; 0x3f;  (* SAR (% r9) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xc8;        (* XOR (% r8) (% r9) *)
  0x4d; 0x29; 0xc8;        (* SUB (% r8) (% r9) *)
  0x4d; 0x89; 0xd3;        (* MOV (% r11) (% r10) *)
  0x49; 0xc1; 0xfb; 0x3f;  (* SAR (% r11) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xda;        (* XOR (% r10) (% r11) *)
  0x4d; 0x29; 0xda;        (* SUB (% r10) (% r11) *)
  0x4d; 0x89; 0xe5;        (* MOV (% r13) (% r12) *)
  0x49; 0xc1; 0xfd; 0x3f;  (* SAR (% r13) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xec;        (* XOR (% r12) (% r13) *)
  0x4d; 0x29; 0xec;        (* SUB (% r12) (% r13) *)
  0x4d; 0x89; 0xf7;        (* MOV (% r15) (% r14) *)
  0x49; 0xc1; 0xff; 0x3f;  (* SAR (% r15) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xfe;        (* XOR (% r14) (% r15) *)
  0x4d; 0x29; 0xfe;        (* SUB (% r14) (% r15) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x21; 0xc8;        (* AND (% rax) (% r9) *)
  0x4c; 0x89; 0xd7;        (* MOV (% rdi) (% r10) *)
  0x4c; 0x21; 0xdf;        (* AND (% rdi) (% r11) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x89; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rdi) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x4c; 0x21; 0xe8;        (* AND (% rax) (% r13) *)
  0x4c; 0x89; 0xf6;        (* MOV (% rsi) (% r14) *)
  0x4c; 0x21; 0xfe;        (* AND (% rsi) (% r15) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x89; 0xb4; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rsi) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xdf; 0x3b;
                           (* SHRD (% rdi) (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x3c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rdi) *)
  0x31; 0xff;              (* XOR (% edi) (% edi) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xee; 0x3b;
                           (* SHRD (% rsi) (% rbp) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rsi) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xcb; 0x3b;
                           (* SHRD (% rbx) (% rcx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xfd; 0x3b;
                           (* SHRD (% rbp) (% rdi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rbp) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x48; 0x89; 0xc5;        (* MOV (% rbp) (% rax) *)
  0x48; 0xc1; 0xfd; 0x3f;  (* SAR (% rbp) (Imm8 (word 63)) *)
  0x4c; 0x21; 0xc5;        (* AND (% rbp) (% r8) *)
  0x48; 0xf7; 0xdd;        (* NEG (% rbp) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x38;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x29; 0xd5;        (* SUB (% rbp) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x0f; 0xac; 0xf1; 0x3b;
                           (* SHRD (% rcx) (% rsi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x4c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rcx) *)
  0x48; 0x0f; 0xac; 0xee; 0x3b;
                           (* SHRD (% rsi) (% rbp) (Imm8 (word 59)) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rsi) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x48; 0x89; 0xc6;        (* MOV (% rsi) (% rax) *)
  0x48; 0xc1; 0xfe; 0x3f;  (* SAR (% rsi) (Imm8 (word 63)) *)
  0x4c; 0x21; 0xe6;        (* AND (% rsi) (% r12) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x38;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x4c; 0x21; 0xf2;        (* AND (% rdx) (% r14) *)
  0x48; 0x29; 0xd6;        (* SUB (% rsi) (% rdx) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xdf; 0x3b;
                           (* SHRD (% rdi) (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x7c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rdi) *)
  0x48; 0x0f; 0xac; 0xf3; 0x3b;
                           (* SHRD (% rbx) (% rsi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x5c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x8b; 0xac; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,136))) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x5c; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0x6c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rbp) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rcx) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x89; 0x74; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rsi) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x5c; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0x6c; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rbp) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x4c; 0x21; 0xc3;        (* AND (% rbx) (% r8) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x29; 0xd3;        (* SUB (% rbx) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x0f; 0xa4; 0xca; 0x01;
                           (* SHLD (% rdx) (% rcx) (Imm8 (word 1)) *)
  0x48; 0xc1; 0xfb; 0x3f;  (* SAR (% rbx) (Imm8 (word 63)) *)
  0x48; 0x01; 0xda;        (* ADD (% rdx) (% rbx) *)
  0xb8; 0x13; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 19)) *)
  0x48; 0xf7; 0xea;        (* IMUL2 (% rdx,% rax) (% rdx) *)
  0x4c; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x4c; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r8) *)
  0x4c; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,72))) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x4c; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r8) *)
  0x4c; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x49; 0x11; 0xd8;        (* ADC (% r8) (% rbx) *)
  0x4c; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r8) *)
  0x48; 0x11; 0xd9;        (* ADC (% rcx) (% rbx) *)
  0x48; 0xc1; 0xe0; 0x3f;  (* SHL (% rax) (Imm8 (word 63)) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x48; 0x89; 0x4c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rcx) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0x4c; 0x21; 0xe1;        (* AND (% rcx) (% r12) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x4c; 0x89; 0xfa;        (* MOV (% rdx) (% r15) *)
  0x4c; 0x21; 0xf2;        (* AND (% rdx) (% r14) *)
  0x48; 0x29; 0xd1;        (* SUB (% rcx) (% rdx) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xca;        (* ADC (% rdx) (% rcx) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x0f; 0xa4; 0xf2; 0x01;
                           (* SHLD (% rdx) (% rsi) (Imm8 (word 1)) *)
  0x48; 0xc1; 0xf9; 0x3f;  (* SAR (% rcx) (Imm8 (word 63)) *)
  0xb8; 0x13; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 19)) *)
  0x48; 0x01; 0xca;        (* ADD (% rdx) (% rcx) *)
  0x48; 0xf7; 0xea;        (* IMUL2 (% rdx,% rax) (% rdx) *)
  0x4c; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,96))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x4c; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r8) *)
  0x4c; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,104))) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x4c; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r8) *)
  0x4c; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,112))) *)
  0x49; 0x11; 0xc8;        (* ADC (% r8) (% rcx) *)
  0x4c; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r8) *)
  0x48; 0x11; 0xce;        (* ADC (% rsi) (% rcx) *)
  0x48; 0xc1; 0xe0; 0x3f;  (* SHL (% rax) (Imm8 (word 63)) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x89; 0x74; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rsi) *)
  0x48; 0x8b; 0xb4; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x8b; 0x24; 0x24;  (* MOV (% r12) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x20;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,32))) *)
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
  0xb8; 0x00; 0x00; 0x00; 0x01;
                           (* MOV (% eax) (Imm32 (word 16777216)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x14;  (* SHL (% rax) (Imm8 (word 20)) *)
  0x48; 0xc1; 0xf8; 0x2d;  (* SAR (% rax) (Imm8 (word 45)) *)
  0xbd; 0x00; 0x00; 0x00; 0x02;
                           (* MOV (% ebp) (Imm32 (word 33554432)) *)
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
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x48; 0xf7; 0xdd;        (* NEG (% rbp) *)
  0x49; 0xf7; 0xd9;        (* NEG (% r9) *)
  0x48; 0x89; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% rbp) *)
  0x4c; 0x89; 0x8c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r9) *)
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
  0xb8; 0x00; 0x00; 0x00; 0x01;
                           (* MOV (% eax) (Imm32 (word 16777216)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x14;  (* SHL (% rax) (Imm8 (word 20)) *)
  0x48; 0xc1; 0xf8; 0x2d;  (* SAR (% rax) (Imm8 (word 45)) *)
  0xbd; 0x00; 0x00; 0x00; 0x02;
                           (* MOV (% ebp) (Imm32 (word 33554432)) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,176))) *)
  0x49; 0x0f; 0xaf; 0xd2;  (* IMUL (% rdx) (% r10) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x0f; 0xaf; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* IMUL (% r10) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x01; 0xd5;        (* ADD (% rbp) (% r10) *)
  0x48; 0x89; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rcx) *)
  0x48; 0x89; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% rbp) *)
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
  0xb8; 0x00; 0x00; 0x00; 0x01;
                           (* MOV (% eax) (Imm32 (word 16777216)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x14;  (* SHL (% rax) (Imm8 (word 20)) *)
  0x48; 0xc1; 0xf8; 0x2d;  (* SAR (% rax) (Imm8 (word 45)) *)
  0xbd; 0x00; 0x00; 0x00; 0x02;
                           (* MOV (% ebp) (Imm32 (word 33554432)) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,176))) *)
  0x49; 0x0f; 0xaf; 0xd1;  (* IMUL (% rdx) (% r9) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x0f; 0xaf; 0x8c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* IMUL (% r9) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x48; 0x89; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rcx) *)
  0x48; 0x89; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% rbp) *)
  0x4d; 0x89; 0xe0;        (* MOV (% r8) (% r12) *)
  0x49; 0x81; 0xe0; 0xff; 0x00; 0x00; 0x00;
                           (* AND (% r8) (Imm32 (word 255)) *)
  0x49; 0xc1; 0xe0; 0x06;  (* SHL (% r8) (Imm8 (word 6)) *)
  0xb8; 0x00; 0x00; 0x00; 0x01;
                           (* MOV (% eax) (Imm32 (word 16777216)) *)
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
  0xbb; 0x00; 0x00; 0x00; 0x02;
                           (* MOV (% ebx) (Imm32 (word 33554432)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x48; 0xc1; 0xfb; 0x1a;  (* SAR (% rbx) (Imm8 (word 26)) *)
  0x41; 0xb9; 0x00; 0x00; 0x00; 0x04;
                           (* MOV (% r9d) (Imm32 (word 67108864)) *)
  0x4d; 0x01; 0xd1;        (* ADD (% r9) (% r10) *)
  0x49; 0xc1; 0xf9; 0x1b;  (* SAR (% r9) (Imm8 (word 27)) *)
  0xb8; 0x00; 0x80; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 32768)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x26;  (* SHL (% rax) (Imm8 (word 38)) *)
  0x48; 0xc1; 0xf8; 0x36;  (* SAR (% rax) (Imm8 (word 54)) *)
  0xbd; 0x00; 0x00; 0x01; 0x00;
                           (* MOV (% ebp) (Imm32 (word 65536)) *)
  0x4c; 0x01; 0xd5;        (* ADD (% rbp) (% r10) *)
  0x48; 0xc1; 0xe5; 0x25;  (* SHL (% rbp) (Imm8 (word 37)) *)
  0x48; 0xc1; 0xfd; 0x36;  (* SAR (% rbp) (Imm8 (word 54)) *)
  0x48; 0x8b; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,176))) *)
  0x49; 0x0f; 0xaf; 0xd1;  (* IMUL (% rdx) (% r9) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x0f; 0xaf; 0x8c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* IMUL (% r9) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x4b; 0x8d; 0x74; 0x1b; 0x01;
                           (* LEA (% rsi) (%%%% (r11,0,r11,&1)) *)
  0x49; 0x89; 0xc8;        (* MOV (% r8) (% rcx) *)
  0x49; 0x89; 0xc2;        (* MOV (% r10) (% rax) *)
  0x49; 0x89; 0xdc;        (* MOV (% r12) (% rbx) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x48; 0x89; 0xb4; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rsi) *)
  0x48; 0xff; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* DEC (Memop Quadword (%% (rsp,144))) *)
  0x0f; 0x85; 0x3d; 0xee; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294962749)) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,32))) *)
  0x49; 0x0f; 0xaf; 0xc0;  (* IMUL (% rax) (% r8) *)
  0x49; 0x0f; 0xaf; 0xca;  (* IMUL (% rcx) (% r10) *)
  0x48; 0x01; 0xc8;        (* ADD (% rax) (% rcx) *)
  0x48; 0xc1; 0xf8; 0x3f;  (* SAR (% rax) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x49; 0xc1; 0xf9; 0x3f;  (* SAR (% r9) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xc8;        (* XOR (% r8) (% r9) *)
  0x4d; 0x29; 0xc8;        (* SUB (% r8) (% r9) *)
  0x49; 0x31; 0xc1;        (* XOR (% r9) (% rax) *)
  0x4d; 0x89; 0xd3;        (* MOV (% r11) (% r10) *)
  0x49; 0xc1; 0xfb; 0x3f;  (* SAR (% r11) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xda;        (* XOR (% r10) (% r11) *)
  0x4d; 0x29; 0xda;        (* SUB (% r10) (% r11) *)
  0x49; 0x31; 0xc3;        (* XOR (% r11) (% rax) *)
  0x4d; 0x89; 0xe5;        (* MOV (% r13) (% r12) *)
  0x49; 0xc1; 0xfd; 0x3f;  (* SAR (% r13) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xec;        (* XOR (% r12) (% r13) *)
  0x4d; 0x29; 0xec;        (* SUB (% r12) (% r13) *)
  0x49; 0x31; 0xc5;        (* XOR (% r13) (% rax) *)
  0x4d; 0x89; 0xf7;        (* MOV (% r15) (% r14) *)
  0x49; 0xc1; 0xff; 0x3f;  (* SAR (% r15) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xfe;        (* XOR (% r14) (% r15) *)
  0x4d; 0x29; 0xfe;        (* SUB (% r14) (% r15) *)
  0x49; 0x31; 0xc7;        (* XOR (% r15) (% rax) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x21; 0xc8;        (* AND (% rax) (% r9) *)
  0x4d; 0x89; 0xd4;        (* MOV (% r12) (% r10) *)
  0x4d; 0x21; 0xdc;        (* AND (% r12) (% r11) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x4d; 0x21; 0xc1;        (* AND (% r9) (% r8) *)
  0x49; 0xf7; 0xd9;        (* NEG (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x49; 0x29; 0xd1;        (* SUB (% r9) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x4c; 0x0f; 0xa4; 0xf8; 0x01;
                           (* SHLD (% rax) (% r15) (Imm8 (word 1)) *)
  0x49; 0xc1; 0xf9; 0x3f;  (* SAR (% r9) (Imm8 (word 63)) *)
  0xbb; 0x13; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 19)) *)
  0x4a; 0x8d; 0x44; 0x08; 0x01;
                           (* LEA (% rax) (%%%% (rax,0,r9,&1)) *)
  0x48; 0xf7; 0xeb;        (* IMUL2 (% rdx,% rax) (% rbx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4d; 0x11; 0xce;        (* ADC (% r14) (% r9) *)
  0x4d; 0x11; 0xcf;        (* ADC (% r15) (% r9) *)
  0x48; 0xc1; 0xe0; 0x3f;  (* SHL (% rax) (Imm8 (word 63)) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x48; 0x0f; 0x49; 0xdd;  (* CMOVNS (% rbx) (% rbp) *)
  0x49; 0x29; 0xdc;        (* SUB (% r12) (% rbx) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x49; 0x19; 0xee;        (* SBB (% r14) (% rbp) *)
  0x49; 0x19; 0xef;        (* SBB (% r15) (% rbp) *)
  0x49; 0x0f; 0xba; 0xf7; 0x3f;
                           (* BTR (% r15) (Imm8 (word 63)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x89; 0x27;        (* MOV (Memop Quadword (%% (rdi,0))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r13) *)
  0x4c; 0x89; 0x77; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r15) *)
  0x48; 0x81; 0xc4; 0xd0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 208)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let bignum_inv_p25519_tmc = define_trimmed "bignum_inv_p25519_tmc" bignum_inv_p25519_mc;;

let BIGNUM_INV_P25519_EXEC = X86_MK_CORE_EXEC_RULE bignum_inv_p25519_tmc;;

(* ------------------------------------------------------------------------- *)
(* Do the main proof for the core that is sometimes inlined elsewhere        *)
(* ------------------------------------------------------------------------- *)

let CORE_INV_P25519_EXEC =
    X86_MK_EXEC_RULE
     ((GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_tmc] THENC TRIM_LIST_CONV)
      `TRIM_LIST (17,18) bignum_inv_p25519_tmc`);;

(* ------------------------------------------------------------------------- *)
(* A localized form of the word_divstep59 proof, very similar but differing  *)
(* both in negation of the output and small register/memory details.         *)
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

let PACKED_DIVSTEP_TAC (n,a,b) i s =
  let k = mk_small_numeral(i-1) in
  X86_STEPS_TAC CORE_INV_P25519_EXEC (s--(s+11)) THEN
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

let LOCAL_WORD_DIVSTEP59_CORRECT = prove
 (`!d f g stackpointer pc.
   nonoverlapping (stackpointer,208) (word pc,0x1419)
   ==> ensures x86
        (\s. bytes_loaded s (word pc)
                  (TRIM_LIST (17,18) bignum_inv_p25519_tmc) /\
             read RIP s = word(pc + 0x4fc) /\
             read RSP s = stackpointer /\
             read (memory :> bytes64(word_add stackpointer (word 152))) s =
             d /\
             read (memory :> bytes64 stackpointer) s = f /\
             read (memory :> bytes64(word_add stackpointer (word 32))) s = g)
        (\s. read RIP s = word(pc + 0x12a2) /\
             (ival d rem &2 = &1 /\
              ival f rem &2 = &1 /\
              abs(ival d) < &2 pow 62
          ==> read RSI s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
              let M = divstep_mat 59 (ival d,ival f,ival g) in
              read R8 s = iword(--(M$1$1)) /\
              read R10 s = iword(--(M$1$2)) /\
              read R12 s = iword(--(M$2$1)) /\
              read R14 s = iword(--(M$2$2))))
          (MAYCHANGE [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP;
                      R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 160),32)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY
    (fun t -> GEN_REWRITE_TAC I [FORALL_IVAL_GEN] THEN
              X_GEN_TAC t THEN STRIP_TAC)
    [`d:int`; `f:int`; `g:int`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]) THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN

  (*** Globalize the odd(d), odd(f) and |d| < 2^62 assumption ***)

  ASM_CASES_TAC `d rem &2 = &1 /\ f rem &2 = &1 /\ abs(d:int) < &2 pow 62` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    X86_QUICKSIM_TAC CORE_INV_P25519_EXEC [`read RSP s = x`] (1--910)] THEN

  (*** The conversion of d to c = (d - 1) / 2 and the first packing ***)

  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (1--14) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_PACK_17]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 17 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read RSI s = a ==> !x. a = x ==> read RSI s = x`)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DIVSTEP_CVEC_PACK THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    DISCH_TAC] THEN

  (*** The first batch of 17 divsteps, the unpacking and the update ***)
  (*** Then the matrix is negated and stored                         ***)

  MAP_EVERY (fun i -> PACKED_DIVSTEP_TAC (`17`,`36`,`55`) i (12*i+3))
            (1--17) THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (219--232) THEN
  BATCH_EXTRACT_TAC DIVSTEP_MAT_UNPACK_17 THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (233--251) THEN
  BATCH_END_TAC `R11` `17` `47` `(&2:int) pow 62` `(&2:int) pow 62 + &34`
    `d0:int` `f0:int` `g0:int` THEN

  (*** The second batch of 17 divsteps, then the first matrix product ***)

  X86_STEPS_TAC CORE_INV_P25519_EXEC (252--261) THEN
  BATCH_START_TAC `R11` `17` DIVSTEP_PACK_17 THEN
  MAP_EVERY (fun i -> PACKED_DIVSTEP_TAC (`17`,`36`,`55`) i (12*i+250))
            (1--17) THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (466--479) THEN
  BATCH_EXTRACT_TAC DIVSTEP_MAT_UNPACK_17 THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (480--510) THEN
  BATCH_END_TAC `RSI` `17` `47` `(&2:int) pow 62 + &34` `(&2:int) pow 62 + &68`
    `d1:int` `f1:int` `g1:int` THEN

  (*** The third batch of 17 divsteps, then the second matrix product ***)

  X86_STEPS_TAC CORE_INV_P25519_EXEC (511--520) THEN
  BATCH_START_TAC `RSI` `17` DIVSTEP_PACK_17 THEN
  MAP_EVERY (fun i -> PACKED_DIVSTEP_TAC (`17`,`36`,`55`) i (12*i+509))
            (1--17) THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (725--738) THEN
  BATCH_EXTRACT_TAC DIVSTEP_MAT_UNPACK_17 THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (739--769) THEN
  BATCH_END_TAC `R11` `17` `47` `(&2:int) pow 62 + &68` `(&2:int) pow 62 + &102`
    `d2:int` `f2:int` `g2:int` THEN

  (*** The final batch of 8 divsteps, matrix product and recovery of d ***)

  X86_STEPS_TAC CORE_INV_P25519_EXEC (770--779) THEN
  BATCH_START_TAC `R11` `8` DIVSTEP_PACK_8 THEN
  MAP_EVERY (fun i -> PACKED_DIVSTEP_TAC (`8`,`18`,`28`) i (12*i+768))
            (1--8) THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (876--889) THEN
  BATCH_EXTRACT_TAC DIVSTEP_MAT_UNPACK_8 THEN
  X86_STEPS_TAC CORE_INV_P25519_EXEC (890--910) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s910" THEN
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
    REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD; GSYM IWORD_INT_NEG] THEN
    REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[imat_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; ISUM_2] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_25519 = new_definition `p_25519 = 57896044618658097711785492504343953926634992332820282019728792003956564819949`;;

let PRIME_P25519 = prove
 (`prime p_25519`,
  REWRITE_TAC[p_25519] THEN (CONV_TAC o PRIME_RULE)
   ["2"; "3"; "5"; "7"; "11"; "13"; "17"; "19"; "23"; "29"; "31"; "37"; "41";
    "43"; "47"; "53"; "59"; "83"; "97"; "103"; "107"; "127"; "131"; "173";
    "223"; "239"; "353"; "419"; "479"; "487"; "991"; "1723"; "2437"; "3727";
    "4153"; "9463"; "32573"; "37853"; "57467"; "65147"; "75707"; "132049";
    "430751"; "569003"; "1923133"; "8574133"; "2773320623"; "72106336199";
    "1919519569386763"; "31757755568855353";
    "75445702479781427272750846543864801";
    "74058212732561358302231226437062788676166966415465897661863160754340907";
"57896044618658097711785492504343953926634992332820282019728792003956564819949"
]);;

let IWORD_CASES_LEMMA = prove
 (`!m:int64.
        word_sub (word_xor m (word_ishr m 63)) (word_ishr m 63) =
        if ival m < &0 then word_neg m else m`,
  GEN_TAC THEN MP_TAC(ISPEC `m:int64` WORD_ISHR_MSB) THEN
  REWRITE_TAC[DIMINDEX_64; GSYM MSB_IVAL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WORD_XOR_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_RULE);;

let IWORD_CASES_ABS_ALT = prove
 (`!m. (if m < &0 then word_neg(iword m) else iword m) = iword(abs m)`,
  GEN_TAC THEN REWRITE_TAC[GSYM IWORD_INT_NEG] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_INT_ARITH_TAC);;

let WORD_AND_ISHR_CASES = prove
 (`!x y:int64. word_and (word_ishr x 63) y =
               if ival x < &0 then y else word 0`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `x:int64` WORD_ISHR_MSB) THEN
  REWRITE_TAC[MSB_IVAL] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WORD_AND_MASK]);;

let TWOS_COMPLEMENT_256 = prove
 (`(&(bignum_of_wordlist[n0;n1;n2;n3]) == x) (mod (&2 pow 256))
   ==> --(&2 pow 255) <= x /\ x:int < &2 pow 255
       ==> x = &(bignum_of_wordlist[n0;n1;n2;n3]) -
               &2 pow 256 * &(bitval(bit 63 n3))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] TWOS_COMPLEMENT)) THEN
  ASM_REWRITE_TAC[ARITH_EQ; NUM_RED_CONV `256 - 1`] THEN
  ANTS_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
  MP_TAC(SYM(ISPEC `n3:int64` BITVAL_MSB)) THEN
  REWRITE_TAC[DIMINDEX_64; NUM_RED_CONV `64 - 1`] THEN MESON_TAC[]);;

let p25519signedredlemma = prove
 (`!n:int.
        abs(n) <= &2 pow 316
        ==> let q = n div &2 pow 255 in
            let q' = if n < &0 then q - &1 else q in
            abs(q') < &2 pow 62 /\
            &0 <= n - q' * &p_25519 /\
            n - q' * &p_25519 < &2 * &p_25519`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `(&2:int) pow 255`] INT_DIVISION) THEN
  ANTS_TAC THENL [INT_ARITH_TAC; REPEAT LET_TAC] THEN
  SPEC_TAC(`n rem &2 pow 255`,`r:int`) THEN
  REWRITE_TAC[p_25519] THEN ASM_INT_ARITH_TAC);;

let CORE_INV_P25519_CORRECT = time prove
 (`!z x n pc stackpointer.
        ALL (nonoverlapping (stackpointer,208))
            [(word pc,0x1419); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0x1419) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (TRIM_LIST (17,18) bignum_inv_p25519_tmc) /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read RIP s = word (pc + 0x1419) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
          (MAYCHANGE [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP;
                      R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,208)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Abbreviate the starting tuple for divstep ***)

  ABBREV_TAC `t:int#int#int = (&1,&p_25519,&n rem &p_25519)` THEN

  (*** Set up the main loop invariant ***)

  ENSURES_WHILE_UP_TAC `9` `pc + 0x4fc` `pc + 0x4fc`
   `\i s.
      read RSP s = stackpointer /\
      read (memory :> bytes64(word_add stackpointer (word 192))) s = z /\
      read (memory :> bytes64(word_add stackpointer (word 144))) s =
      word(10 - i) /\
      read (memory :> bytes64(word_add stackpointer (word 152))) s =
      iword(divstep_d (59 * i) t) /\
      (&(read (memory :> bytes(stackpointer,8 * 4)) s) ==
       --(&1) pow i * divstep_f (59 * i) t) (mod (&2 pow 256)) /\
      (&(read (memory :> bytes(word_add stackpointer (word 32),8 * 4)) s) ==
       --(&1) pow i * divstep_g (59 * i) t) (mod (&2 pow 256)) /\
      read (memory :> bytes(word_add stackpointer (word 64),8 * 4)) s <
      2 * p_25519 /\
      read (memory :> bytes(word_add stackpointer (word 96),8 * 4)) s <
      2 * p_25519 /\
      (--(&1) pow i * divstep_f (59 * i) t ==
       &n * &2 pow (59 * (10 - i)) *
       &(read (memory :> bytes(word_add stackpointer (word 64),8 * 4)) s))
      (mod (&p_25519)) /\
      (--(&1) pow i * divstep_g (59 * i) t ==
       &n * &2 pow (59 * (10 - i)) *
       &(read (memory :> bytes(word_add stackpointer (word 96),8 * 4)) s))
      (mod (&p_25519)) /\
     (p_25519 divides n
      ==> read (memory :> bytes(word_add stackpointer (word 64),8 * 4)) s = 0)`
  THEN REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initial holding of the invariant ***)
    (*** Latter part is more or less a copy of bignum_mod_p25519_4 proof ***)

    BIGNUM_TERMRANGE_TAC `4` `n:num` THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 4)) s0` THEN
    X86_ACCSTEPS_TAC CORE_INV_P25519_EXEC
      [19;20;21;22;25;26;27;28] (1--49) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; SUB_0] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; GSYM WORD_IWORD] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCARD_STATE_TAC "s49" THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM INT_OF_NUM_CLAUSES; p_25519;
                GSYM INT_REM_EQ] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[INT_REM_REM; INT_MUL_LID; INT_MUL_RID; GSYM p_25519] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ABBREV_TAC `b <=> bit 63 (n_3:int64)` THEN
    SUBGOAL_THEN
     `val(n_3:int64) DIV 2 EXP 63 = bitval b /\
      n DIV 2 EXP 255 = bitval b`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      EXPAND_TAC "b" THEN REWRITE_TAC[BIT_VAL] THEN
      SUBGOAL_THEN `val(n_3:int64) DIV 2 EXP 63 < 2` MP_TAC THENL
       [MP_TAC(SPEC `n_3:int64` VAL_BOUND_64) THEN ARITH_TAC;
        SPEC_TAC(`val(n_3:int64) DIV 2 EXP 63`,`bb:num`)] THEN
      CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[ARITH; BITVAL_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(val(word_mul (word_add (word 1) (word (bitval b)))
                     (word 19:int64))):real =
      &19 * (&1 + &(bitval b))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_MUL; DIMINDEX_64; VAL_WORD_BITVAL] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[MULT_SYM] THEN
      MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(val(word_or n_3 (word 9223372036854775808):int64)):real =
      &(val n_3) + &2 pow 63 * (&1 - &(bitval b))`
    SUBST_ALL_TAC THENL
     [ONCE_REWRITE_TAC[WORD_BITWISE_RULE
       `word_or x m = word_or (word_and x (word_not m)) m`] THEN
      SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
       `word_and (word_and x (word_not m)) m = word 0`] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC
     [`255`;
      `if n < (bitval b + 1) * p_25519
       then &n - &(bitval b) * &p_25519
       else &n - (&(bitval b) + &1) * &p_25519:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_25519] THEN ARITH_TAC;
      REWRITE_TAC[p_25519] THEN ARITH_TAC;
      ALL_TAC;
      ASM_SIMP_TAC[REAL_OF_NUM_MOD; EQT_ELIM
       ((REWRITE_CONV[p_25519] THENC (EQT_INTRO o ARITH_RULE))
        `n < 2 EXP (64 * 4)
         ==> n DIV p_25519 =
             if n < (n DIV 2 EXP 255 + 1) * p_25519
             then n DIV 2 EXP 255 else n DIV 2 EXP 255 + 1`)] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES]] THEN
    SUBGOAL_THEN `n < (bitval b + 1) * p_25519 <=> ~carry_s22` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
      EXISTS_TAC `256` THEN
      EXPAND_TAC "n" THEN REWRITE_TAC[p_25519; bignum_of_wordlist] THEN
      REWRITE_TAC[REAL_BITVAL_NOT; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      EXPAND_TAC "n" THEN REWRITE_TAC[COND_SWAP; bignum_of_wordlist] THEN
      REWRITE_TAC[p_25519; GSYM REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
      REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `carry_s22:bool` THEN
      ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
      REAL_INTEGER_TAC];

    (*** Main invariant proof ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    GHOST_INTRO_TAC `f:num` `read (memory :> bytes (stackpointer,8 * 4))` THEN
    GHOST_INTRO_TAC `g:num`
     `read (memory :> bytes (word_add stackpointer (word 32),8 * 4))` THEN
    GHOST_INTRO_TAC `u:num`
     `read (memory :> bytes (word_add stackpointer (word 64),8 * 4))` THEN
    GHOST_INTRO_TAC `v:num`
     `read (memory :> bytes (word_add stackpointer (word 96),8 * 4))` THEN
    REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
    MAP_EVERY (BIGNUM_TERMRANGE_TAC `4`) [`f:num`; `g:num`] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "f_"
     `read (memory :> bytes(stackpointer,8 * 4)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "g_"
     `read (memory :> bytes(word_add stackpointer (word 32),8 * 4)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "u_"
     `read (memory :> bytes(word_add stackpointer (word 64),8 * 4)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "v_"
     `read (memory :> bytes(word_add stackpointer (word 96),8 * 4)) s0` THEN

    MP_TAC(SPECL
     [`iword (divstep_d (59 * i) t):int64`;
      `f_0:int64`; `g_0:int64`; `stackpointer:int64`; `pc:num`]
     LOCAL_WORD_DIVSTEP59_CORRECT) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    X86_BIGSTEP_TAC CORE_INV_P25519_EXEC "s1" THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN

    SUBGOAL_THEN `ival(f_0:int64) rem &2 = &1` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(--(&1) pow i * divstep_f (59 * i) t) rem &2` THEN
      EXPAND_TAC "t" THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[INT_REM_EQ];
        ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
        ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
        CONV_TAC INT_REDUCE_CONV THEN CONV_TAC INT_REM_DOWN_CONV THEN
        REWRITE_TAC[INT_POW_ONE; INT_MUL_LID] THEN
        MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_25519] THEN
        CONV_TAC INT_REDUCE_CONV] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
       `(z:int == y) (mod q)
        ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r)
                ==> (x == y) (mod p)`)) THEN
      EXISTS_TAC `(&2:int) pow 64` THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
      CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
      EXPAND_TAC "f" THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
      REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
      REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
      REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
      SIMP_TAC[VAL_BOUND_64; MOD_LT];
      ALL_TAC] THEN

    SUBGOAL_THEN `abs(divstep_d (59 * i) t) < &2 pow 62` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN W(MP_TAC o
       PART_MATCH (lhand o rand o lhand) DIVSTEP_D_BOUND o lhand o snd) THEN
      MATCH_MP_TAC(INT_ARITH
       `e:int < &59 * &9
        ==> abs(x - abs(&1)) <= &2 * e ==> x < &2 pow 62`) THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN ASM BOUNDER_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ival(iword(divstep_d (59 * i) t):int64) = divstep_d (59 * i) t`
    SUBST1_TAC THENL
     [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN
    ANTS_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[DIVSTEP_D_PARITY] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN

    SUBGOAL_THEN
     `divstep_d 59 (divstep_d (59 * i) t,ival(f_0:int64),ival(g_0:int64)) =
      divstep_d (59 * (i + 1)) t`
    SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `59 * (i + 1) = 59 + 59 * i`] THEN
      TRANS_TAC EQ_TRANS
       `divstep_d 59 (divstep_d (59 * i) t,
                      --(&1) pow i * ival(f_0:int64),
                      --(&1) pow i * ival(g_0:int64))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[INT_POW_NEG; INT_POW_ONE] THEN
        COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_LNEG; INT_MUL_LID] THEN
        ASM_SIMP_TAC[DIVSTEP_D_NEG];
        ALL_TAC] THEN
      REWRITE_TAC[DIVSTEP_DFG_ADD] THEN
      MATCH_MP_TAC DIVSTEP_D_CONGRUENCE THEN CONJ_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
       `(z:int == i * y) (mod q)
        ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r) /\
                i pow 2 = &1
                ==> (i * x == y) (mod p)`)) THEN
      EXISTS_TAC `(&2:int) pow 64` THEN
      SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
      REWRITE_TAC[INT_POW_POW] THEN
      REWRITE_TAC[INT_POW_NEG; EVEN_MULT; ARITH_EVEN; INT_POW_ONE] THEN
      MAP_EVERY EXPAND_TAC ["f"; "g"] THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
      REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
      REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
      REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
      SIMP_TAC[VAL_BOUND_64; MOD_LT];
      ALL_TAC] THEN

    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV let_CONV)) THEN
    MAP_EVERY ABBREV_TAC
     [`mm = divstep_mat 59
             (divstep_d (59 * i) t,ival(f_0:int64),ival(g_0:int64))`;
      `m00 = --((mm:int^2^2)$1$1)`;
      `m01 = --((mm:int^2^2)$1$2)`;
      `m10 = --((mm:int^2^2)$2$1)`;
      `m11 = --((mm:int^2^2)$2$2)`] THEN
    STRIP_TAC THEN

    (*** The trivial fact that we loop back ***)

    X86_STEPS_TAC CORE_INV_P25519_EXEC (2--4) THEN
    SUBGOAL_THEN
     `word_sub (word (10 - i)) (word 1):int64 = word(10 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `10 - (i + 1) = (10 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 9 ==> 1 <= 10 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(word(10 - (i + 1)):int64) = 0)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
    THENL
     [VAL_INT64_TAC `10 - (i + 1)` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i < 9` THEN ARITH_TAC;
      ALL_TAC] THEN

    (*** Sign-magnitude breakdown of matrix entries ***)

    X86_STEPS_TAC CORE_INV_P25519_EXEC (5--20) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IWORD_CASES_LEMMA]) THEN

    SUBGOAL_THEN
     `abs(m00:int) <= &2 pow 59 /\
      abs(m01:int) <= &2 pow 59 /\
      abs(m10:int) <= &2 pow 59 /\
      abs(m11:int) <= &2 pow 59`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m00"; "m01"; "m10"; "m11"; "mm"] THEN
      REWRITE_TAC[INT_ABS_NEG] THEN
      SIMP_TAC[INT_ABS_BOUNDS; DIVSTEP_MAT_BOUNDS; INT_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ival(iword m00:int64) = m00 /\
      ival(iword m01:int64) = m01 /\
      ival(iword m10:int64) = m10 /\
      ival(iword m11:int64) = m11`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th)
    THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
      REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[INT_ARITH
       `abs(m:int) <= &2 pow 59 ==> --(&2 pow 63) <= m /\ m < &2 pow 63`];
      ALL_TAC] THEN

    SUBGOAL_THEN
     `ival(word_neg(iword m00:int64)) = --m00 /\
      ival(word_neg(iword m01:int64)) = --m01 /\
      ival(word_neg(iword m10:int64)) = --m10 /\
      ival(word_neg(iword m11:int64)) = --m11`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th)
    THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
      MATCH_MP_TAC(WORD_ARITH
       `!x:N word. abs(ival(x)) < &2 pow (dimindex(:N) - 1)
                   ==> ival(word_neg x) = --ival x`) THEN
      ASM_REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
      MATCH_MP_TAC(INT_ARITH `x:int <= &2 pow 59 ==> x < &2 pow 63`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN

    RULE_ASSUM_TAC(REWRITE_RULE[IWORD_CASES_ABS_ALT]) THEN

    SUBGOAL_THEN
     `val(iword(abs m00):int64) <= 2 EXP 59 /\
      val(iword(abs m01):int64) <= 2 EXP 59 /\
      val(iword(abs m10):int64) <= 2 EXP 59 /\
      val(iword(abs m11):int64) <= 2 EXP 59`
    (STRIP_ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV) THENL
     [REWRITE_TAC[iword] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC VAL_WORD_LE THEN
      SIMP_TAC[GSYM INT_OF_NUM_CLAUSES; INT_OF_NUM_OF_INT; INT_ABS_POS;
               INT_REM_POS_EQ] THEN
      REWRITE_TAC[DIMINDEX_64] THEN MATCH_MP_TAC INT_REM_LE THEN
      ASM_REWRITE_TAC[INT_ABS_POS];
      ALL_TAC] THEN

    SUBGOAL_THEN
     `abs(real_of_int m00) = &(val(iword(abs m00):int64)) /\
      abs(real_of_int m01) = &(val(iword(abs m01):int64)) /\
      abs(real_of_int m10) = &(val(iword(abs m10):int64)) /\
      abs(real_of_int m11) = &(val(iword(abs m11):int64))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN REPEAT CONJ_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_VAL_IWORD THEN
      REWRITE_TAC[INT_ABS_POS; DIMINDEX_64] THEN
      ASM_SIMP_TAC[INT_ARITH `x:int <= &2 pow 59 ==> x < &2 pow 64`];
      ALL_TAC] THEN

    SUBGOAL_THEN
     `word_ishr(iword m00:int64) 63 = word_neg(word(bitval(m00 < &0))) /\
      word_ishr(iword m01:int64) 63 = word_neg(word(bitval(m01 < &0))) /\
      word_ishr(iword m10:int64) 63 = word_neg(word(bitval(m10 < &0))) /\
      word_ishr(iword m11:int64) 63 = word_neg(word(bitval(m11 < &0)))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
    THENL
     [REWRITE_TAC[GSYM DIMINDEX_64; ARITH_RULE `63 = 64 - 1`] THEN
      REWRITE_TAC[WORD_ISHR_MSB; MSB_IVAL] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN

    (*** Starting offset, common to both accumulations ***)

    X86_ACCSTEPS_TAC CORE_INV_P25519_EXEC [25;31] (21--32) THEN

    (*** Accumulation of new f and g (then keep 2 accumulations above) ***)

    X86_ACCSTEPS_TAC CORE_INV_P25519_EXEC
     [36;37;38;41;42;43;47;48;49;52;53;54;58;59;60;
      63;64;65;71;72;73;76;77;78;84;85;86;89;90;91;
      97;98;99;102;103;104;113;114;115;121;122;123;
      124;135;136;137;143;144;145;146]
     (33--150) THEN
    MAP_EVERY ABBREV_TAC
     [`fup = bignum_of_wordlist
              [sum_s42;sum_s64;sum_s90;sum_s123;sum_s124]`;
      `gup = bignum_of_wordlist
              [sum_s53;sum_s77;sum_s103;sum_s145;sum_s146]`] THEN
    SUBGOAL_THEN
     `(&fup:int ==
       --(&1) pow i *
       (m00 * divstep_f (59 * i) t + m01 * divstep_g (59 * i) t))
      (mod (&2 pow 320)) /\
      (&gup:int ==
       --(&1) pow i *
       (m10 * divstep_f (59 * i) t + m11 * divstep_g (59 * i) t))
      (mod (&2 pow 320))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[INT_ARITH
       `i * (m * x + n * y):int = m * (i * x) + n * i * y`] THEN
      CONJ_TAC THEN MAP_EVERY
       (SUBST1_TAC o C SPEC
         (INT_ARITH `!m:int. m = if m < &0 then --(abs m) else abs m`))
       [`m00:int`; `m01:int`; `m10:int`; `m11:int`] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
      REPLICATE_TAC 2 (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[WORD_XOR_MASK; WORD_AND_MASK] THEN
      REWRITE_TAC[WORD_AND_ISHR_CASES; WORD_SUB_LZERO; REAL_VAL_WORD_NOT;
                  VAL_WORD_0; DIMINDEX_64] THEN
      STRIP_TAC THEN MAP_EVERY UNDISCH_TAC
       [`(&f == --(&1) pow i * divstep_f (59 * i) t) (mod (&2 pow 256))`;
        `(&g == --(&1) pow i * divstep_g (59 * i) t) (mod (&2 pow 256))`] THEN
      MAP_EVERY EXPAND_TAC ["f"; "g"; "t"] THEN
      (DISCH_THEN(MP_TAC o MATCH_MP TWOS_COMPLEMENT_256) THEN ANTS_TAC THENL
       [MATCH_MP_TAC(INT_ARITH `abs(x:int) < e ==> --e <= x /\ x < e`) THEN
        REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NEG; INT_ABS_NUM] THEN
        REWRITE_TAC[INT_POW_ONE; INT_MUL_LID] THEN MATCH_MP_TAC(INT_ARITH
         `--(e - &1):int <= g /\ g < e - &1 ==> abs(g) < e`) THEN
        MATCH_MP_TAC DIVSTEP_G_BOUNDS THEN
        REWRITE_TAC[p_25519] THEN INT_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
       DISCH_THEN(MP_TAC o MATCH_MP TWOS_COMPLEMENT_256) THEN ANTS_TAC THENL
        [MATCH_MP_TAC(INT_ARITH `abs(x:int) < e ==> --e <= x /\ x < e`) THEN
         REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NEG; INT_ABS_NUM] THEN
         REWRITE_TAC[INT_POW_ONE; INT_MUL_LID] THEN MATCH_MP_TAC(INT_ARITH
          `--(e - &1):int <= g /\ g < e - &1 ==> abs(g) < e`) THEN
         MATCH_MP_TAC DIVSTEP_F_BOUNDS THEN
         REWRITE_TAC[p_25519] THEN INT_ARITH_TAC;
         DISCH_THEN SUBST1_TAC]) THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_OF_NUM_EQ] THEN
      MAP_EVERY EXPAND_TAC ["fup"; "gup"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      ACCUMULATOR_ASSUM_LIST(fun ths ->
        ASSUM_LIST(fun cths ->
           let tts = filter (is_ratconst o rand o concl)
                            (GEN_DECARRY_RULE cths ths) in
           REWRITE_TAC tts)) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH] THEN
      REWRITE_TAC[BIT_WORD_NOT; COND_SWAP; DIMINDEX_64; ARITH] THEN
      REPEAT(COND_CASES_TAC THEN
        ASM_REWRITE_TAC[WORD_NEG_0; VAL_WORD_0; REAL_VAL_WORD_NEG;
                        BITVAL_CLAUSES; DIMINDEX_64]) THEN
      REAL_INTEGER_TAC;

      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        fst o chop_list 2 o rev) THEN
      STRIP_TAC] THEN

    (*** Accumulation of new u and v values before reduction ***)
    (*** Keep all the accumulations for the modular reductions ***)

    X86_ACCSTEPS_TAC CORE_INV_P25519_EXEC
     [156;157;158;161;162;163;167;169;170;173;174;175;
      180;181;182;185;186;187;191;193;194;197;198;199;
      204;205;206;209;210;211;215;217;218;221;222;223;
      230;231;232;237;238;239;240;248;251;254;256;
      258;265;266;267;272;273;274;275;283;286;289;291;293]
     (151--294) THEN
    MAP_EVERY ABBREV_TAC
     [`uup = bignum_of_wordlist
              [sum_s162; sum_s186; sum_s210; sum_s239; sum_s240]`;
      `vup = bignum_of_wordlist
              [sum_s174; sum_s198; sum_s222; sum_s274; sum_s275]`] THEN
    SUBGOAL_THEN
     `(&uup:int == m00 * &u + m01 * &v) (mod (&2 pow 320)) /\
      (&vup:int == m10 * &u + m11 * &v) (mod (&2 pow 320))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MAP_EVERY
       (SUBST1_TAC o C SPEC
         (INT_ARITH `!m:int. m = if m < &0 then --(abs m) else abs m`))
       [`m00:int`; `m01:int`; `m10:int`; `m11:int`] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
      REPLICATE_TAC 2 (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[WORD_XOR_MASK; WORD_AND_MASK] THEN
      REWRITE_TAC[WORD_AND_ISHR_CASES; WORD_SUB_LZERO; REAL_VAL_WORD_NOT;
                  VAL_WORD_0; DIMINDEX_64] THEN
      STRIP_TAC THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_OF_NUM_EQ] THEN
      MAP_EVERY EXPAND_TAC ["uup"; "vup"; "u"; "v"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      ACCUMULATOR_ASSUM_LIST(fun ths ->
        ASSUM_LIST(fun cths ->
           let tts = filter (is_ratconst o rand o concl)
                            (GEN_DECARRY_RULE cths ths) in
           REWRITE_TAC tts)) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH] THEN
      REWRITE_TAC[BIT_WORD_NOT; COND_SWAP; DIMINDEX_64; ARITH] THEN
      ASM_REWRITE_TAC[WORD_NEG_0; VAL_WORD_0; REAL_VAL_WORD_NEG;
                      BITVAL_CLAUSES; DIMINDEX_64] THEN
      REAL_INTEGER_TAC;
      ALL_TAC] THEN

    (*** Finish the simulation before proceeding ***)

    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s294" THEN

    (*** Stepping mathematics for divstep ***)

    REWRITE_TAC[ARITH_RULE `59 * (i + 1) = 59 + 59 * i`] THEN
    REWRITE_TAC[DIVSTEP_DFG_ADD] THEN

    MP_TAC(SPECL
     [`divstep_d (59 * i) t`; `divstep_f (59 * i) t`; `divstep_g (59 * i) t`;
      `59`] DIVSTEP_MAT) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "t" THEN MATCH_MP_TAC DIVSTEP_F_ODD THEN
      REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV;
      GEN_REWRITE_TAC LAND_CONV [CART_EQ]] THEN
    SIMP_TAC[DIMINDEX_2; FORALL_2; imat_vmul; VECTOR_2;
             ISUM_2; LAMBDA_BETA; ARITH] THEN

    SUBGOAL_THEN
     `divstep_mat 59
      (divstep_d (59 * i) t,divstep_f (59 * i) t,divstep_g (59 * i) t) =
      divstep_mat 59 (divstep_d (59 * i) t,ival(f_0:int64),ival(g_0:int64))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `divstep_mat 59
         (divstep_d (59 * i) t,
          --(&1) pow i * ival(f_0:int64),
          --(&1) pow i * ival(g_0:int64))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE THEN CONJ_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
         `(z:int == i * y) (mod q)
          ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r) /\
                  i pow 2 = &1
                  ==> (y == i * x) (mod p)`)) THEN
        EXISTS_TAC `(&2:int) pow 64` THEN
        SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
        REWRITE_TAC[INT_POW_POW] THEN
        REWRITE_TAC[INT_POW_NEG; EVEN_MULT; ARITH_EVEN; INT_POW_ONE] THEN
        MAP_EVERY EXPAND_TAC ["f"; "g"] THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
        REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
        REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
        REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
        REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
        REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
        SIMP_TAC[VAL_BOUND_64; MOD_LT];
        REWRITE_TAC[INT_POW_NEG; INT_POW_ONE] THEN
        COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_LNEG; INT_MUL_LID] THEN
        ASM_SIMP_TAC[DIVSTEP_MAT_NEG]];
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
       [INT_ARITH `m * x + n * y:int = e * z <=>
                   --m * x + --n * y = e * --z`] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o GSYM)] THEN

    (*** The two right-shifts are easy now ***)

    GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INT_CONG_TRANS THENL
       [EXISTS_TAC `&fup div &2 pow 59`;
        EXISTS_TAC `&gup div &2 pow 59`] THEN
      (CONJ_TAC THENL
        [REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_DIV; INT_OF_NUM_CLAUSES] THEN
         REWRITE_TAC[GSYM num_congruent] THEN
         MAP_EVERY EXPAND_TAC ["fup"; "gup"] THEN
         GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [bignum_of_wordlist] THEN
         REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 59 * 2 EXP 5`] THEN
         SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT_ADD; ARITH_EQ; EXP_EQ_0] THEN
         SIMP_TAC[bignum_of_wordlist; VAL_WORD_SUBWORD_JOIN_64;
                  ARITH_LE; ARITH_LT] THEN
         CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN
         REWRITE_TAC[REAL_CONGRUENCE; EXP_EQ_0; ARITH_EQ] THEN
         REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD] THEN
         REAL_INTEGER_TAC;
         MATCH_MP_TAC INT_CONG_DIV THEN
         REWRITE_TAC[INT_OF_NUM_EQ; INT_POW_EQ_0; ARITH_EQ; INT_POW_ADD] THEN
         ASM_REWRITE_TAC[INT_ARITH
          `e * (i * --(&1) pow 1) * x:int = i * e * --x`] THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
            INT_CONG_INT_DIVIDES_MODULUS)) THEN
         REWRITE_TAC[GSYM INT_POW_ADD] THEN
         SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH]]);
      ALL_TAC] THEN

    (*** The basic modular reduction mathematics ***)

    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    SUBGOAL_THEN
     `abs(m00 * &u + m01 * &v:int) <= &2 pow 316 /\
      abs(m10 * &u + m11 * &v:int) <= &2 pow 316`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(INT_ARITH
       `abs(x) <= &2 pow 59 * &2 pow 256 /\
        abs(y) <= &2 pow 59 * &2 pow 256
        ==> abs(x + y:int) <= &2 pow 316`) THEN
      REWRITE_TAC[INT_ABS_MUL] THEN
      CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL2 THEN
      ASM_REWRITE_TAC[INT_ABS_NUM; INT_POS; INT_ABS_POS] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
      MAP_EVERY UNDISCH_TAC [`u < 2 * p_25519`; `v < 2 * p_25519`] THEN
      REWRITE_TAC[p_25519] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
        (SPEC `m10 * &u + m11 * &v:int` p25519signedredlemma)) THEN
    MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
        (SPEC `m00 * &u + m01 * &v:int` p25519signedredlemma)) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY ABBREV_TAC
     [`usgn <=> m00 * &u + m01 * &v:int < &0`;
      `vsgn <=> m10 * &u + m11 * &v:int < &0`;
      `uq = (m00 * &u + m01 * &v) div &2 pow 255`;
      `vq = (m10 * &u + m11 * &v) div &2 pow 255`;
      `uq':int = if usgn then uq - &1 else uq`;
      `vq':int = if vsgn then vq - &1 else vq`] THEN
    STRIP_TAC THEN STRIP_TAC THEN

    SUBGOAL_THEN
     `&(bignum_of_wordlist [sum_s248; sum_s251; sum_s254; sum_s258]):int =
      (m00 * &u + m01 * &v) - uq' * &p_25519 /\
      &(bignum_of_wordlist [sum_s283; sum_s286; sum_s289; sum_s293]):int =
      (m10 * &u + m11 * &v) - vq' * &p_25519`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
       [CONJ_TAC THEN
        REWRITE_TAC[INT_POW_ADD; INT_ARITH
         `(--(&1) pow i * --(&1) pow 1) * x:int = --(&1) pow i * --x`] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
         `e * f:int = x
          ==> coprime(e,p) /\
              (f' * n * e * t == i * x) (mod p)
          ==> (i * f == n * t * (f' - q * p)) (mod p)`)) THEN
        (CONJ_TAC THENL
          [REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_coprime] THEN
           REWRITE_TAC[COPRIME_LEXP; p_25519; ARITH_EQ] THEN
           CONV_TAC COPRIME_CONV;
           REWRITE_TAC[GSYM INT_POW_ADD]]) THEN
        ASM_SIMP_TAC[ARITH_RULE
         `i < 9 ==> (59 + 59 * (10 - (i + 1))) = 59 * (10 - i)`] THEN
        MAP_EVERY UNDISCH_TAC
         [`(--(&1) pow i * divstep_f (59 * i) t ==
            &n * &2 pow (59 * (10 - i)) * &u)
           (mod &p_25519)`;
          `(--(&1) pow i * divstep_g (59 * i) t ==
           &n * &2 pow (59 * (10 - i)) * &v)
           (mod &p_25519)`] THEN
        CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["uq'"; "uq"; "usgn"] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `m01:int = &0` SUBST1_TAC THENL
       [SUBST1_TAC(SYM(ASSUME `--((mm:int^2^2)$1$2) = m01`));
        REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; p_25519;
                    INT_ADD_LID; INT_LT_REFL; INT_DIV_ZERO] THEN
        INT_ARITH_TAC] THEN
      REWRITE_TAC[INT_NEG_EQ_0] THEN
      EXPAND_TAC "mm" THEN MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN
      SUBGOAL_THEN `g = 0` MP_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_EQ];
        EXPAND_TAC "g" THEN
        SIMP_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL; IVAL_WORD_0]] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (MESON[INT_CONG_IMP_EQ;INT_SUB_RZERO]
        `(x == y) (mod n) ==> y:int = &0 /\ abs(x) < n ==> x = &0`)) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[INT_ENTIRE] THEN DISJ2_TAC THEN
        EXPAND_TAC "t" THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
        ASM_REWRITE_TAC[INT_REM_EQ_0; GSYM num_divides];
        REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_CLAUSES] THEN
        EXPAND_TAC "g" THEN BOUNDER_TAC[]]] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
    EXISTS_TAC `(&2:int) pow 256` THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC(INT_ARITH
        `&x:int < p /\ &0 <= y /\ y < p ==> abs(&x - y) < p`) THEN
       CONJ_TAC THENL
        [REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN BOUNDER_TAC[]; ALL_TAC] THEN
       ASM_REWRITE_TAC[] THEN
       TRANS_TAC INT_LTE_TRANS `&2 * &p_25519:int` THEN
       ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_25519] THEN INT_ARITH_TAC;
       ALL_TAC]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(y':int == y) (mod q) ==>  p divides q /\ (x == y' - z) (mod p)
      ==> (x == y - z) (mod p)`)) THEN
    SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THENL

    (*** The two actual modular reductions ***)

     [ABBREV_TAC `qu:int64 =
        word_add (word_subword
                  ((word_join:int64->int64->int128) sum_s240 sum_s239) (63,64))
                 (word_ishr sum_s240 63)` THEN

      SUBGOAL_THEN
       `word_subword ((word_join:int64->int64->int128) sum_s240 sum_s239)
                     (63,64):int64 =
        word(uup DIV 2 EXP 255)`
      SUBST_ALL_TAC THENL
       [EXPAND_TAC "uup" THEN
        CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
        REWRITE_TAC[word_subword; VAL_WORD_JOIN; WORD_EQ] THEN
        REWRITE_TAC[CONG; DIMINDEX_64; DIMINDEX_128; MOD_MOD_REFL] THEN
        SIMP_TAC[MOD_LT; VAL_BOUND_64; ARITH_RULE
         `v < 2 EXP 64 /\ w < 2 EXP 64 ==> 2 EXP 64 * v + w < 2 EXP 128`] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `word_ishr (sum_s240:int64) 63 = word_neg(word(bitval usgn))`
      SUBST_ALL_TAC THENL
       [REWRITE_TAC[ARITH_RULE `63 = 64 - 1`; GSYM DIMINDEX_64;
                    WORD_ISHR_MSB] THEN
        REPLICATE_TAC 3 AP_TERM_TAC THEN REWRITE_TAC[MSB_VAL] THEN
        MP_TAC(SPECL [`320`; `uup:num`; `m00 * &u + m01 * &v:int`]
            TWOS_COMPLEMENT) THEN
        ASM_REWRITE_TAC[ARITH_EQ; DIMINDEX_64] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
        REWRITE_TAC[ARITH_RULE
         `2 EXP 319 <= n <=> ~(n DIV 2 EXP 319 = 0)`] THEN
        EXPAND_TAC "uup" THEN
        CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [BOUNDER_TAC []; ALL_TAC] THEN
          UNDISCH_TAC `abs(m00 * &u + m01 * &v:int) <= &2 pow 316` THEN
          CONV_TAC INT_ARITH;
          SIMP_TAC[DIV_EQ_0; ARITH_EQ; EXP_EQ_0; NOT_LT]];
        ALL_TAC] THEN
      SUBGOAL_THEN `word(uup DIV 2 EXP 255):int64 = iword uq`
      SUBST_ALL_TAC THENL
       [EXPAND_TAC "uq" THEN
        REWRITE_TAC[WORD_IWORD; GSYM INT_OF_NUM_DIV;
                    GSYM INT_OF_NUM_CLAUSES] THEN
        REWRITE_TAC[IWORD_EQ] THEN MATCH_MP_TAC INT_CONG_DIV2 THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
         (REWRITE_RULE[IMP_CONJ] INT_CONG_INT_DIVIDES_MODULUS)) THEN
        REWRITE_TAC[GSYM INT_POW_ADD; DIMINDEX_64] THEN
        MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `word_add (iword uq) (word_neg (word (bitval usgn))):int64 =
        iword uq'`
      SUBST_ALL_TAC THENL
       [EXPAND_TAC "uq'" THEN POP_ASSUM_LIST(K ALL_TAC) THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
        CONV_TAC WORD_RULE;
        FIRST_ASSUM(MP_TAC o AP_TERM `ival:int64->int`)] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) IVAL_IWORD o
        lhand o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
        ASM_SIMP_TAC[INT_ARITH
         `abs(x:int) < &2 pow 62 ==> --(&2 pow 63) <= x /\ x < &2 pow 63`];
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST_ALL_TAC] THEN
      MAP_EVERY ABBREV_TAC
       [`mullo_sgn:int64 = word_zx (iword(&19 * ival(qu:int64)):int128)`;
        `mulhi_sgn:int64 =
          word_zx (word_ushr (iword(&19 * ival(qu:int64)):int128) 64)`] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
          fst o chop_list 5 o snd o chop_list 45 o rev) THEN
      SUBGOAL_THEN
       `word_shl mullo_sgn 63:int64 = word_shl qu 63`
      SUBST1_TAC THENL
       [EXPAND_TAC "mullo_sgn" THEN
        REWRITE_TAC[GSYM DIMINDEX_64; ARITH_RULE `63 = 64 - 1`] THEN
        REWRITE_TAC[WORD_SHL_LSB; BIT_WORD_ZX; BIT_IWORD] THEN
        REWRITE_TAC[DIMINDEX_64; DIMINDEX_128; INT_POW; INT_DIV_1] THEN
        CONV_TAC NUM_REDUCE_CONV THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[GSYM(CONJUNCT2 INT_REM_2_DIVIDES)] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM IVAL_REM_2] THEN
        ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN CONV_TAC INT_REDUCE_CONV THEN
        MP_TAC(SPEC `ival(qu:int64)` INT_REM_2_CASES) THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
        REWRITE_TAC[BITVAL_CLAUSES];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(&2 pow 64 * &(val(mulhi_sgn:int64)) + &(val(mullo_sgn:int64)) ==
         &19 * ival(qu:int64)) (mod (&2 pow 128))`
      MP_TAC THENL
       [MAP_EVERY EXPAND_TAC ["mullo_sgn"; "mulhi_sgn"] THEN
        MP_TAC(SPECL [`&19 * ival(qu:int64)`; `(&2:int) pow 64`]
          INT_DIVISION_SIMP) THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
        MATCH_MP_TAC(INTEGER_RULE
         `e * e:int = p /\ y = y' /\ (x == x') (mod e)
          ==> (e * x + y == x' * e + y') (mod p)`) THEN
        CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
        REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_USHR; DIV_MOD] THEN
        REWRITE_TAC[DIMINDEX_64; GSYM EXP_ADD; ARITH_RULE `64 + 64 = 128`] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_DIV; GSYM INT_OF_NUM_REM] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
        REWRITE_TAC[GSYM DIMINDEX_128;
                   REWRITE_RULE[GSYM INT_REM_EQ] VAL_IWORD_CONG] THEN
        SIMP_TAC[GSYM INT_REM_EQ; INT_DIV_REM; INT_POS; INT_POW_LE] THEN
        REWRITE_TAC[DIMINDEX_128; GSYM INT_POW_ADD] THEN
        REWRITE_TAC[ARITH_RULE `64 + 64 = 128`; INT_REM_REM] THEN
        REWRITE_TAC[INT_REM_EQ] THEN
        MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
        EXISTS_TAC `(&2:int) pow dimindex(:128)` THEN
        REWRITE_TAC[VAL_IWORD_CONG] THEN
        SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT; DIMINDEX_128];
        ALL_TAC] THEN
      REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN DISCH_THEN(MP_TAC o MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] TWOS_COMPLEMENT)) THEN
      REWRITE_TAC[ARITH_EQ; ARITH_RULE `128 - 1 = 127`] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `abs(ival(qu:int64)) < &2 pow 62` THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&19 * ival(qu:int64) < &0 <=> usgn` SUBST1_TAC THENL
       [REWRITE_TAC[INT_ARITH `&19 * x:int < &0 <=> x < &0`] THEN
        FIRST_X_ASSUM(fun th ->
          GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM th]) THEN
        MAP_EVERY EXPAND_TAC ["uq"; "usgn"] THEN
        CONV_TAC INT_ARITH;
        DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
      SIMP_TAC[VAL_BOUND_64; ARITH_RULE
       `l < 2 EXP 64
        ==> (2 EXP 64 * h + l) DIV 2 EXP 127 = h DIV 2 EXP (64 - 1)`] THEN
      REWRITE_TAC[GSYM DIMINDEX_64; GSYM BITVAL_MSB;
                  ARITH_RULE `63 = 64 - 1`; WORD_ISHR_MSB] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN
       `ival(qu:int64) * &p_25519 = &2 pow 255 * ival qu - &19 * ival qu`
      SUBST1_TAC THENL
       [REWRITE_TAC[p_25519] THEN CONV_TAC INT_ARITH;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[VAL_WORD_SHL; GSYM REAL_OF_NUM_CLAUSES;
                  REAL_OF_NUM_MOD; DIMINDEX_64; REAL_VAL_WORD_MASK] THEN
      REWRITE_TAC[IVAL_VAL] THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE; INT_OF_NUM_EQ;
                  INT_POW_EQ_0; ARITH_EQ] THEN
      REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN EXPAND_TAC "uup" THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;

      (*** Now the other reduction, basically the same logic ***)

      ABBREV_TAC `qv:int64 =
        word_add (word_subword
                  ((word_join:int64->int64->int128) sum_s275 sum_s274) (63,64))
                 (word_ishr sum_s275 63)` THEN

      SUBGOAL_THEN
       `word_subword ((word_join:int64->int64->int128) sum_s275 sum_s274)
                     (63,64):int64 =
        word(vup DIV 2 EXP 255)`
      SUBST_ALL_TAC THENL
       [EXPAND_TAC "vup" THEN
        CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
        REWRITE_TAC[word_subword; VAL_WORD_JOIN; WORD_EQ] THEN
        REWRITE_TAC[CONG; DIMINDEX_64; DIMINDEX_128; MOD_MOD_REFL] THEN
        SIMP_TAC[MOD_LT; VAL_BOUND_64; ARITH_RULE
         `v < 2 EXP 64 /\ w < 2 EXP 64 ==> 2 EXP 64 * v + w < 2 EXP 128`] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `word_ishr (sum_s275:int64) 63 = word_neg(word(bitval vsgn))`
      SUBST_ALL_TAC THENL
       [REWRITE_TAC[ARITH_RULE `63 = 64 - 1`; GSYM DIMINDEX_64;
                    WORD_ISHR_MSB] THEN
        REPLICATE_TAC 3 AP_TERM_TAC THEN REWRITE_TAC[MSB_VAL] THEN
        MP_TAC(SPECL [`320`; `vup:num`; `m10 * &u + m11 * &v:int`]
            TWOS_COMPLEMENT) THEN
        ASM_REWRITE_TAC[ARITH_EQ; DIMINDEX_64] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
        REWRITE_TAC[ARITH_RULE
         `2 EXP 319 <= n <=> ~(n DIV 2 EXP 319 = 0)`] THEN
        EXPAND_TAC "vup" THEN
        CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [BOUNDER_TAC []; ALL_TAC] THEN
          UNDISCH_TAC `abs(m10 * &u + m11 * &v:int) <= &2 pow 316` THEN
          CONV_TAC INT_ARITH;
          SIMP_TAC[DIV_EQ_0; ARITH_EQ; EXP_EQ_0; NOT_LT]];
        ALL_TAC] THEN
      SUBGOAL_THEN `word(vup DIV 2 EXP 255):int64 = iword vq`
      SUBST_ALL_TAC THENL
       [EXPAND_TAC "vq" THEN
        REWRITE_TAC[WORD_IWORD; GSYM INT_OF_NUM_DIV;
                    GSYM INT_OF_NUM_CLAUSES] THEN
        REWRITE_TAC[IWORD_EQ] THEN MATCH_MP_TAC INT_CONG_DIV2 THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
         (REWRITE_RULE[IMP_CONJ] INT_CONG_INT_DIVIDES_MODULUS)) THEN
        REWRITE_TAC[GSYM INT_POW_ADD; DIMINDEX_64] THEN
        MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `word_add (iword vq) (word_neg (word (bitval vsgn))):int64 =
        iword vq'`
      SUBST_ALL_TAC THENL
       [EXPAND_TAC "vq'" THEN POP_ASSUM_LIST(K ALL_TAC) THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
        CONV_TAC WORD_RULE;
        FIRST_ASSUM(MP_TAC o AP_TERM `ival:int64->int`)] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) IVAL_IWORD o
        lhand o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
        ASM_SIMP_TAC[INT_ARITH
         `abs(x:int) < &2 pow 62 ==> --(&2 pow 63) <= x /\ x < &2 pow 63`];
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST_ALL_TAC] THEN
      MAP_EVERY ABBREV_TAC
       [`mullo_sgn:int64 = word_zx (iword(&19 * ival(qv:int64)):int128)`;
        `mulhi_sgn:int64 =
          word_zx (word_ushr (iword(&19 * ival(qv:int64)):int128) 64)`] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
          fst o chop_list 5 o snd o chop_list 57 o rev) THEN
      SUBGOAL_THEN
       `word_shl mullo_sgn 63:int64 = word_shl qv 63`
      SUBST1_TAC THENL
       [EXPAND_TAC "mullo_sgn" THEN
        REWRITE_TAC[GSYM DIMINDEX_64; ARITH_RULE `63 = 64 - 1`] THEN
        REWRITE_TAC[WORD_SHL_LSB; BIT_WORD_ZX; BIT_IWORD] THEN
        REWRITE_TAC[DIMINDEX_64; DIMINDEX_128; INT_POW; INT_DIV_1] THEN
        CONV_TAC NUM_REDUCE_CONV THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[GSYM(CONJUNCT2 INT_REM_2_DIVIDES)] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM IVAL_REM_2] THEN
        ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN CONV_TAC INT_REDUCE_CONV THEN
        MP_TAC(SPEC `ival(qv:int64)` INT_REM_2_CASES) THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
        REWRITE_TAC[BITVAL_CLAUSES];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(&2 pow 64 * &(val(mulhi_sgn:int64)) + &(val(mullo_sgn:int64)) ==
         &19 * ival(qv:int64)) (mod (&2 pow 128))`
      MP_TAC THENL
       [MAP_EVERY EXPAND_TAC ["mullo_sgn"; "mulhi_sgn"] THEN
        MP_TAC(SPECL [`&19 * ival(qv:int64)`; `(&2:int) pow 64`]
          INT_DIVISION_SIMP) THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
        MATCH_MP_TAC(INTEGER_RULE
         `e * e:int = p /\ y = y' /\ (x == x') (mod e)
          ==> (e * x + y == x' * e + y') (mod p)`) THEN
        CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
        REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_USHR; DIV_MOD] THEN
        REWRITE_TAC[DIMINDEX_64; GSYM EXP_ADD; ARITH_RULE `64 + 64 = 128`] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_DIV; GSYM INT_OF_NUM_REM] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
        REWRITE_TAC[GSYM DIMINDEX_128;
                   REWRITE_RULE[GSYM INT_REM_EQ] VAL_IWORD_CONG] THEN
        SIMP_TAC[GSYM INT_REM_EQ; INT_DIV_REM; INT_POS; INT_POW_LE] THEN
        REWRITE_TAC[DIMINDEX_128; GSYM INT_POW_ADD] THEN
        REWRITE_TAC[ARITH_RULE `64 + 64 = 128`; INT_REM_REM] THEN
        REWRITE_TAC[INT_REM_EQ] THEN
        MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
        EXISTS_TAC `(&2:int) pow dimindex(:128)` THEN
        REWRITE_TAC[VAL_IWORD_CONG] THEN
        SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT; DIMINDEX_128];
        ALL_TAC] THEN
      REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN DISCH_THEN(MP_TAC o MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] TWOS_COMPLEMENT)) THEN
      REWRITE_TAC[ARITH_EQ; ARITH_RULE `128 - 1 = 127`] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `abs(ival(qv:int64)) < &2 pow 62` THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&19 * ival(qv:int64) < &0 <=> vsgn` SUBST1_TAC THENL
       [REWRITE_TAC[INT_ARITH `&19 * x:int < &0 <=> x < &0`] THEN
        FIRST_X_ASSUM(fun th ->
          GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM th]) THEN
        MAP_EVERY EXPAND_TAC ["vq"; "vsgn"] THEN
        CONV_TAC INT_ARITH;
        DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
      SIMP_TAC[VAL_BOUND_64; ARITH_RULE
       `l < 2 EXP 64
        ==> (2 EXP 64 * h + l) DIV 2 EXP 127 = h DIV 2 EXP (64 - 1)`] THEN
      REWRITE_TAC[GSYM DIMINDEX_64; GSYM BITVAL_MSB;
                  ARITH_RULE `63 = 64 - 1`; WORD_ISHR_MSB] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN
       `ival(qv:int64) * &p_25519 = &2 pow 255 * ival qv - &19 * ival qv`
      SUBST1_TAC THENL
       [REWRITE_TAC[p_25519] THEN CONV_TAC INT_ARITH;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[VAL_WORD_SHL; GSYM REAL_OF_NUM_CLAUSES;
                  REAL_OF_NUM_MOD; DIMINDEX_64; REAL_VAL_WORD_MASK] THEN
      REWRITE_TAC[IVAL_VAL] THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE; INT_OF_NUM_EQ;
                  INT_POW_EQ_0; ARITH_EQ] THEN
      REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN EXPAND_TAC "vup" THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];

    (*** Because of the peculiar loop structure, completely trivial ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    X86_SIM_TAC CORE_INV_P25519_EXEC [] THEN ASM_REWRITE_TAC[];

    ALL_TAC] THEN

  (*** Start on the tail computation, with similar divstep reasoning ***)

  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN
  REWRITE_TAC[ARITH_RULE `59 * 9 = 531`] THEN
  GHOST_INTRO_TAC `f:num` `read (memory :> bytes (stackpointer,8 * 4))` THEN
  GHOST_INTRO_TAC `g:num`
   `read (memory :> bytes (word_add stackpointer (word 32),8 * 4))` THEN
  GHOST_INTRO_TAC `u:num`
   `read (memory :> bytes (word_add stackpointer (word 64),8 * 4))` THEN
  GHOST_INTRO_TAC `v:num`
   `read (memory :> bytes (word_add stackpointer (word 96),8 * 4))` THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (BIGNUM_TERMRANGE_TAC `4`) [`f:num`; `g:num`] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "f_"
   `read (memory :> bytes(stackpointer,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "g_"
   `read (memory :> bytes(word_add stackpointer (word 32),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "u_"
   `read (memory :> bytes(word_add stackpointer (word 64),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "v_"
   `read (memory :> bytes(word_add stackpointer (word 96),8 * 4)) s0` THEN
  MP_TAC(SPECL
   [`iword (divstep_d 531 t):int64`;
    `f_0:int64`; `g_0:int64`; `stackpointer:int64`; `pc:num`]
   LOCAL_WORD_DIVSTEP59_CORRECT) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  X86_BIGSTEP_TAC CORE_INV_P25519_EXEC "s1" THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN

  SUBGOAL_THEN `ival(f_0:int64) rem &2 = &1` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(--(&1) pow 9 * divstep_f 531 t) rem &2` THEN
    EXPAND_TAC "t" THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_REM_EQ];
      ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
      ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
      CONV_TAC INT_REDUCE_CONV THEN CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_POW_ONE; INT_MUL_LID] THEN
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_25519] THEN
      CONV_TAC INT_REDUCE_CONV] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(z:int == y) (mod q)
      ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r)
              ==> (x == y) (mod p)`)) THEN
    EXISTS_TAC `(&2:int) pow 64` THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
    REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
    REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
    REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    SIMP_TAC[VAL_BOUND_64; MOD_LT];
    ALL_TAC] THEN

  SUBGOAL_THEN `abs(divstep_d 531 t) < &2 pow 62` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN W(MP_TAC o
     PART_MATCH (lhand o rand o lhand) DIVSTEP_D_BOUND o lhand o snd) THEN
    MATCH_MP_TAC(INT_ARITH
     `e:int < &532
      ==> abs(x - abs(&1)) <= &2 * e ==> x < &2 pow 62`) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ival(iword(divstep_d 531 t):int64) = divstep_d 531 t`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[DIVSTEP_D_PARITY] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `divstep_d 59 (divstep_d 531 t,ival(f_0:int64),ival(g_0:int64)) =
    divstep_d 590 t`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `590 = 59 + 531`] THEN
    TRANS_TAC EQ_TRANS
     `divstep_d 59 (divstep_d 531 t,
                    --(&1) pow 9 * ival(f_0:int64),
                    --(&1) pow 9 * ival(g_0:int64))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INT_POW_NEG; INT_POW_ONE] THEN
      COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_LNEG; INT_MUL_LID] THEN
      ASM_SIMP_TAC[DIVSTEP_D_NEG];
      ALL_TAC] THEN
    REWRITE_TAC[DIVSTEP_DFG_ADD] THEN
    MATCH_MP_TAC DIVSTEP_D_CONGRUENCE THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(z:int == i * y) (mod q)
      ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r) /\
              i pow 2 = &1
              ==> (i * x == y) (mod p)`)) THEN
    EXISTS_TAC `(&2:int) pow 64` THEN
    SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
    REWRITE_TAC[INT_POW_POW] THEN
    REWRITE_TAC[INT_POW_NEG; EVEN_MULT; ARITH_EVEN; INT_POW_ONE] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
    REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
    REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
    REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    SIMP_TAC[VAL_BOUND_64; MOD_LT];
    ALL_TAC] THEN

  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV let_CONV)) THEN
  MAP_EVERY ABBREV_TAC
   [`mm = divstep_mat 59
           (divstep_d 531 t,ival(f_0:int64),ival(g_0:int64))`;
    `m00 = --((mm:int^2^2)$1$1)`;
    `m01 = --((mm:int^2^2)$1$2)`;
    `m10 = --((mm:int^2^2)$2$1)`;
    `m11 = --((mm:int^2^2)$2$2)`] THEN
  STRIP_TAC THEN

  (*** Complete all the simulation first ***)

  X86_ACCSTEPS_TAC CORE_INV_P25519_EXEC
   [35;39;40;41;44;45;46;50;51;52;55;56;57;
    61;62;63;66;67;68;73;74;75;80;81;82;83;91;92;93;94;
    96;98;99;100;101]
   (2--107) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s115" THEN
  MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 255` THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p_25519`; `n:num`] INVERSE_MOD_BOUND) THEN
    REWRITE_TAC[p_25519] THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Deploy the divstep bound to deduce g = 0 ***)

  MP_TAC(SPECL [`&p_25519:int`; `&n rem &p_25519`; `256`; `590`]
        IDIVSTEP_ENDTOEND_BITS_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[p_25519] THEN INT_ARITH_TAC;
    STRIP_TAC] THEN

  (*** Sign-magnitude breakdown of matrix entries ***)

  RULE_ASSUM_TAC(REWRITE_RULE[IWORD_CASES_LEMMA]) THEN
  SUBGOAL_THEN
   `abs(m00:int) <= &2 pow 59 /\
    abs(m01:int) <= &2 pow 59 /\
    abs(m10:int) <= &2 pow 59 /\
    abs(m11:int) <= &2 pow 59`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m00"; "m01"; "m10"; "m11"; "mm"] THEN
    REWRITE_TAC[INT_ABS_NEG] THEN
    SIMP_TAC[INT_ABS_BOUNDS; DIVSTEP_MAT_BOUNDS; INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ival(iword m00:int64) = m00 /\
    ival(iword m01:int64) = m01 /\
    ival(iword m10:int64) = m10 /\
    ival(iword m11:int64) = m11`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th)
  THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[INT_ARITH
     `abs(m:int) <= &2 pow 59 ==> --(&2 pow 63) <= m /\ m < &2 pow 63`];
    ALL_TAC] THEN

  SUBGOAL_THEN
   `ival(word_neg(iword m00:int64)) = --m00 /\
    ival(word_neg(iword m01:int64)) = --m01 /\
    ival(word_neg(iword m10:int64)) = --m10 /\
    ival(word_neg(iword m11:int64)) = --m11`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th)
  THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC(WORD_ARITH
     `!x:N word. abs(ival(x)) < &2 pow (dimindex(:N) - 1)
                 ==> ival(word_neg x) = --ival x`) THEN
    ASM_REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
    MATCH_MP_TAC(INT_ARITH `x:int <= &2 pow 59 ==> x < &2 pow 63`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  RULE_ASSUM_TAC(REWRITE_RULE[IWORD_CASES_ABS_ALT]) THEN

  SUBGOAL_THEN
   `val(iword(abs m00):int64) <= 2 EXP 59 /\
    val(iword(abs m01):int64) <= 2 EXP 59 /\
    val(iword(abs m10):int64) <= 2 EXP 59 /\
    val(iword(abs m11):int64) <= 2 EXP 59`
  (STRIP_ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV) THENL
   [REWRITE_TAC[iword] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC VAL_WORD_LE THEN
    SIMP_TAC[GSYM INT_OF_NUM_CLAUSES; INT_OF_NUM_OF_INT; INT_ABS_POS;
             INT_REM_POS_EQ] THEN
    REWRITE_TAC[DIMINDEX_64] THEN MATCH_MP_TAC INT_REM_LE THEN
    ASM_REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN

  SUBGOAL_THEN
   `abs(real_of_int m00) = &(val(iword(abs m00):int64)) /\
    abs(real_of_int m01) = &(val(iword(abs m01):int64)) /\
    abs(real_of_int m10) = &(val(iword(abs m10):int64)) /\
    abs(real_of_int m11) = &(val(iword(abs m11):int64))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN REPEAT CONJ_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_VAL_IWORD THEN
    REWRITE_TAC[INT_ABS_POS; DIMINDEX_64] THEN
    ASM_SIMP_TAC[INT_ARITH `x:int <= &2 pow 59 ==> x < &2 pow 64`];
    ALL_TAC] THEN

  SUBGOAL_THEN
   `word_ishr(iword m00:int64) 63 = word_neg(word(bitval(m00 < &0))) /\
    word_ishr(iword m01:int64) 63 = word_neg(word(bitval(m01 < &0))) /\
    word_ishr(iword m10:int64) 63 = word_neg(word(bitval(m10 < &0))) /\
    word_ishr(iword m11:int64) 63 = word_neg(word(bitval(m11 < &0)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
  THENL
   [REWRITE_TAC[GSYM DIMINDEX_64; ARITH_RULE `63 = 64 - 1`] THEN
    REWRITE_TAC[WORD_ISHR_MSB; MSB_IVAL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Stepping mathematics for divstep ***)

  MP_TAC(SPECL
     [`divstep_d 531 t`; `divstep_f 531 t`; `divstep_g 531 t`;
      `59`] DIVSTEP_MAT) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC DIVSTEP_F_ODD THEN
    REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV;
    GEN_REWRITE_TAC LAND_CONV [CART_EQ]] THEN
  SIMP_TAC[DIMINDEX_2; FORALL_2; imat_vmul; VECTOR_2;
           ISUM_2; LAMBDA_BETA; ARITH] THEN

  SUBGOAL_THEN
   `divstep_mat 59 (divstep_d 531 t,divstep_f 531 t,divstep_g 531 t) = mm`
  SUBST1_TAC THENL
   [EXPAND_TAC "mm" THEN
    W(MP_TAC o PART_MATCH (rand o rand) DIVSTEP_MAT_NEG o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[INT_ARITH `--x:int = --(&1) pow 9 * x`] THEN
    MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(z:int == i * y) (mod q)
      ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r) /\
              i pow 2 = &1
              ==> (y == i * x) (mod p)`)) THEN
    EXISTS_TAC `(&2:int) pow 64` THEN
    SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
    REWRITE_TAC[INT_POW_POW] THEN
    REWRITE_TAC[INT_POW_NEG; EVEN_MULT; ARITH_EVEN; INT_POW_ONE] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
    REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
    REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
    REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    SIMP_TAC[VAL_BOUND_64; MOD_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [INT_ARITH `m * x + n * y:int = e * z <=>
               --m * x + --n * y = e * --z`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN

  (*** Final f sign in non-degenerate case ***)

  MP_TAC(GEN `x:int64` (ISPEC `x:int64` WORD_ISHR_MSB)) THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ABBREV_TAC
   `bsgn <=> bit 63 (word_add (word_mul f_0 (iword m00))
                              (word_mul g_0 (iword m01)):int64)` THEN

  (*** Accumulation of pre-reduction u value ***)

  ABBREV_TAC
   `uup = bignum_of_wordlist [sum_s45;sum_s56;sum_s67;sum_s82;sum_s83]` THEN

  SUBGOAL_THEN
   `(&uup:int ==
     --(&1) pow bitval bsgn *
     (m00 * &u + m01 * &v)) (mod (&2 pow 320))`
  ASSUME_TAC THENL
   [REWRITE_TAC[INT_POW_NEG; EVEN_BITVAL; COND_SWAP; INT_POW_ONE] THEN
    MAP_EVERY
     (SUBST1_TAC o C SPEC
       (INT_ARITH `!m:int. m = if m < &0 then --(abs m) else abs m`))
     [`m00:int`; `m01:int`] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev o
        snd o chop_list 9) THEN
    REPLICATE_TAC 3 (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_REWRITE_TAC[WORD_XOR_MASK; WORD_AND_MASK; WORD_NOT_MASK] THEN
    REWRITE_TAC[WORD_AND_ISHR_CASES; WORD_SUB_LZERO; REAL_VAL_WORD_NOT;
      WORD_NEG_0; WORD_NEG_NEG; WORD_SUB_0; VAL_WORD_0; DIMINDEX_64] THEN
    STRIP_TAC THEN

    REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
    REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_OF_NUM_EQ] THEN
    MAP_EVERY EXPAND_TAC ["uup"; "u"; "v"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_ASSUM_LIST(fun ths ->
      ASSUM_LIST(fun cths ->
         let tts = filter (is_ratconst o rand o concl)
                          (GEN_DECARRY_RULE cths ths) in
         REWRITE_TAC tts)) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH] THEN
    REWRITE_TAC[BIT_WORD_NOT; COND_SWAP; DIMINDEX_64; ARITH] THEN
    ASM_REWRITE_TAC[WORD_NEG_0; VAL_WORD_0; REAL_VAL_WORD_NEG;
                    BITVAL_CLAUSES; DIMINDEX_64] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev o
      fst o chop_list 9) THEN
    STRIP_TAC] THEN

  (*** The basic modular reduction mathematics ***)

  ABBREV_TAC `fsgn:int = -- &1 pow bitval bsgn` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `abs(fsgn * (m00 * &u + m01 * &v):int) <= &2 pow 316`
  ASSUME_TAC THENL
   [EXPAND_TAC "fsgn" THEN
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NEG; INT_POW_ONE;
                INT_ABS_NUM; INT_MUL_LID] THEN
    MATCH_MP_TAC(INT_ARITH
     `abs(x) <= &2 pow 59 * &2 pow 256 /\
      abs(y) <= &2 pow 59 * &2 pow 256
      ==> abs(x + y:int) <= &2 pow 316`) THEN
    REWRITE_TAC[INT_ABS_MUL] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL2 THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; INT_POS; INT_ABS_POS] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
    MAP_EVERY UNDISCH_TAC [`u < 2 * p_25519`; `v < 2 * p_25519`] THEN
    REWRITE_TAC[p_25519] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
      (SPEC `fsgn * (m00 * &u + m01 * &v):int` p25519signedredlemma)) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`usgn <=> fsgn * (m00 * &u + m01 * &v):int < &0`;
    `uq = (fsgn * (m00 * &u + m01 * &v)) div &2 pow 255`;
    `uq':int = if usgn then uq - &1 else uq`] THEN
  STRIP_TAC THEN

  SUBGOAL_THEN
   `word_subword ((word_join:int64->int64->int128) sum_s83 sum_s82)
                 (63,64):int64 =
    word(uup DIV 2 EXP 255)`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "uup" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[word_subword; VAL_WORD_JOIN; WORD_EQ] THEN
    REWRITE_TAC[CONG; DIMINDEX_64; DIMINDEX_128; MOD_MOD_REFL] THEN
    SIMP_TAC[MOD_LT; VAL_BOUND_64; ARITH_RULE
     `v < 2 EXP 64 /\ w < 2 EXP 64 ==> 2 EXP 64 * v + w < 2 EXP 128`] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN `bit 63 (sum_s83:int64) <=> usgn` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM DIMINDEX_64; ARITH_RULE `63 = 64 - 1`; MSB_VAL] THEN
    REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
    MP_TAC(SPECL [`320`; `uup:num`; `fsgn * (m00 * &u + m01 * &v):int`]
        TWOS_COMPLEMENT) THEN
    ASM_REWRITE_TAC[ARITH_EQ; DIMINDEX_64] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
    REWRITE_TAC[ARITH_RULE
     `2 EXP 319 <= n <=> ~(n DIV 2 EXP 319 = 0)`] THEN
    EXPAND_TAC "uup" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [BOUNDER_TAC []; ALL_TAC] THEN
      UNDISCH_TAC `abs(fsgn * (m00 * &u + m01 * &v):int) <= &2 pow 316` THEN
      CONV_TAC INT_ARITH;
      SIMP_TAC[DIV_EQ_0; ARITH_EQ; EXP_EQ_0; NOT_LT]];
    ALL_TAC] THEN

  SUBGOAL_THEN `word(uup DIV 2 EXP 255):int64 = iword uq`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "uq" THEN
    REWRITE_TAC[WORD_IWORD; GSYM INT_OF_NUM_DIV;
                GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[IWORD_EQ] THEN MATCH_MP_TAC INT_CONG_DIV2 THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] INT_CONG_INT_DIVIDES_MODULUS)) THEN
    REWRITE_TAC[GSYM INT_POW_ADD; DIMINDEX_64] THEN
    MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
  ABBREV_TAC
   `qu:int64 =
    word_add (iword uq)
             (word(val(word_neg(word(bitval usgn):int64)) + 1))` THEN
  SUBGOAL_THEN
   `word_add (iword uq)
             (word(val(word_neg(word(bitval usgn):int64)) + 1)):int64 =
    iword(uq' + &1)`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "uq'" THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_RULE;
    FIRST_ASSUM(MP_TAC o AP_TERM `ival:int64->int`)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IVAL_IWORD o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
    ASM_SIMP_TAC[INT_ARITH
     `abs(x:int) < &2 pow 62
      ==> --(&2 pow 63) <= x + &1 /\ x + &1 < &2 pow 63`];
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST_ALL_TAC o MATCH_MP (INT_ARITH
     `u + &1:int = v ==> u = v - &1`))] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [INT_ARITH `&0:int <= f - (q - &1) * p <=> --p <= f - q * p`;
    INT_ARITH `f - (q - &1) * p:int < &2 * p <=> f - q * p < p`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_SUB_ADD]) THEN

  MAP_EVERY ABBREV_TAC
   [`mullo_sgn:int64 = word_zx (iword(ival(qu:int64) * &19):int128)`;
    `mulhi_sgn:int64 =
      word_zx (word_ushr (iword(ival(qu:int64) * &19):int128) 64)`] THEN

  SUBGOAL_THEN
   `word_shl mullo_sgn 63:int64 = word_shl qu 63`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "mullo_sgn" THEN
    REWRITE_TAC[GSYM DIMINDEX_64; ARITH_RULE `63 = 64 - 1`] THEN
    REWRITE_TAC[WORD_SHL_LSB; BIT_WORD_ZX; BIT_IWORD] THEN
    REWRITE_TAC[DIMINDEX_64; DIMINDEX_128; INT_POW; INT_DIV_1] THEN
    CONV_TAC NUM_REDUCE_CONV THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT2 INT_REM_2_DIVIDES)] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM IVAL_REM_2] THEN
    ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN CONV_TAC INT_REDUCE_CONV THEN
    MP_TAC(SPEC `ival(qu:int64)` INT_REM_2_CASES) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES];
    ALL_TAC] THEN

  SUBGOAL_THEN
   `(&2 pow 64 * &(val(mulhi_sgn:int64)) + &(val(mullo_sgn:int64)) ==
     &19 * ival(qu:int64)) (mod (&2 pow 128))`
  MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["mullo_sgn"; "mulhi_sgn"] THEN
    ONCE_REWRITE_TAC[INT_ARITH `x * &19:int = &19 * x`] THEN
    MP_TAC(SPECL [`&19 * ival(qu:int64)`; `(&2:int) pow 64`]
      INT_DIVISION_SIMP) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `e * e:int = p /\ y = y' /\ (x == x') (mod e)
      ==> (e * x + y == x' * e + y') (mod p)`) THEN
    CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_USHR; DIV_MOD] THEN
    REWRITE_TAC[DIMINDEX_64; GSYM EXP_ADD; ARITH_RULE `64 + 64 = 128`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_DIV; GSYM INT_OF_NUM_REM] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[GSYM DIMINDEX_128;
               REWRITE_RULE[GSYM INT_REM_EQ] VAL_IWORD_CONG] THEN
    SIMP_TAC[GSYM INT_REM_EQ; INT_DIV_REM; INT_POS; INT_POW_LE] THEN
    REWRITE_TAC[DIMINDEX_128; GSYM INT_POW_ADD] THEN
    REWRITE_TAC[ARITH_RULE `64 + 64 = 128`; INT_REM_REM] THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
    EXISTS_TAC `(&2:int) pow dimindex(:128)` THEN
    REWRITE_TAC[VAL_IWORD_CONG] THEN
    SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT; DIMINDEX_128];
    ALL_TAC] THEN

  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN DISCH_THEN(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] TWOS_COMPLEMENT)) THEN
  REWRITE_TAC[ARITH_EQ; ARITH_RULE `128 - 1 = 127`] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `abs(ival(qu:int64) - &1) < &2 pow 62` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&19 * ival(qu:int64) < &0 <=> usgn` SUBST1_TAC THENL
   [REWRITE_TAC[INT_ARITH `&19 * x:int < &0 <=> x < &0`] THEN
    UNDISCH_TAC
     `(if usgn then uq - &1 else uq) = ival(qu:int64) - &1` THEN
    MAP_EVERY EXPAND_TAC ["uq"; "usgn"] THEN
    CONV_TAC INT_ARITH;
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  SIMP_TAC[VAL_BOUND_64; ARITH_RULE
   `l < 2 EXP 64
    ==> (2 EXP 64 * h + l) DIV 2 EXP 127 = h DIV 2 EXP (64 - 1)`] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; GSYM BITVAL_MSB; EQ_BITVAL] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN

  SUBGOAL_THEN
   `(&(bignum_of_wordlist [sum_s91; sum_s92; sum_s93; sum_s96]):int ==
     fsgn * (m00 * &u + m01 * &v) -
     ival(qu:int64) * &p_25519) (mod (&2 pow 256))`
  MP_TAC THENL
   [POP_ASSUM MP_TAC THEN
    SUBGOAL_THEN
     `ival(qu:int64) * &p_25519 = &2 pow 255 * ival qu - &19 * ival qu`
    SUBST1_TAC THENL
     [REWRITE_TAC[p_25519] THEN CONV_TAC INT_ARITH;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(u:int == v) (mod q) ==> p divides q /\ (x == u - qp) (mod p)
      ==> (x == v - qp) (mod p)`)) THEN
    SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
          fst o chop_list 5 o rev) THEN
    REWRITE_TAC[VAL_WORD_SHL; GSYM REAL_OF_NUM_CLAUSES;
                REAL_OF_NUM_MOD; DIMINDEX_64; REAL_VAL_WORD_MASK] THEN
    REWRITE_TAC[IVAL_VAL] THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE; INT_OF_NUM_EQ;
                INT_POW_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN EXPAND_TAC "uup" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `word_add sum_s94 (word_shl qu 63):int64 = sum_s96`
  SUBST_ALL_TAC THENL
   [ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o el 4) THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES; GSYM VAL_CONG; DIMINDEX_64] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x. x MOD 2 EXP 64`) THEN
    REWRITE_TAC[MOD_MULT_ADD; VAL_WORD_ADD; VAL_WORD_BITVAL] THEN
    REWRITE_TAC[DIMINDEX_64; CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
    SIMP_TAC[];
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 255`)]] THEN

 (*** Now finally handle the degenerate case ***)

  ASM_CASES_TAC `p_25519 divides n` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC th THEN EXPAND_TAC "u" THEN SUBST_ALL_TAC th) THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         STRIP_ASSUME_TAC th) THEN
    SUBGOAL_THEN `m01:int = &0` SUBST_ALL_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `--((mm:int^2^2)$1$2) = m01`)) THEN
      REWRITE_TAC[INT_NEG_EQ_0] THEN
      EXPAND_TAC "mm" THEN MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN
      SUBGOAL_THEN `g = 0` MP_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_EQ];
        EXPAND_TAC "g" THEN
        SIMP_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL; IVAL_WORD_0]] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (MESON[INT_CONG_IMP_EQ;INT_SUB_RZERO]
        `(x == y) (mod n) ==> y:int = &0 /\ abs(x) < n ==> x = &0`)) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[INT_ENTIRE] THEN DISJ2_TAC THEN
        EXPAND_TAC "t" THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
        ASM_REWRITE_TAC[INT_REM_EQ_0; GSYM num_divides];
        REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_CLAUSES] THEN
        EXPAND_TAC "g" THEN BOUNDER_TAC[]];
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_IWORD])] THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE
     [INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID; INT_LT_REFL]) THEN
    UNDISCH_TAC `~usgn` THEN DISCH_THEN(SUBST_ALL_TAC o EQF_INTRO) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_DIV_ZERO]) THEN
    UNDISCH_THEN `&0:int = uq` (SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP (INT_ARITH
     `&0:int = q - &1 ==> q = &1`)) THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID] THEN
    REWRITE_TAC[INT_SUB_LZERO; INT_MUL_LID] THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_IWORD]) THEN
    UNDISCH_THEN `word 1:int64 = qu` (SUBST_ALL_TAC o SYM) THEN

    ACCUMULATOR_POP_ASSUM_LIST
     (MP_TAC o end_itlist CONJ o rev o fst o chop_list 4) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
        TWOS_COMPLEMENT)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC INT_REDUCE_CONV THEN BOUNDER_TAC[];
      DISCH_THEN(MP_TAC o last o CONJUNCTS)] THEN
    REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; INT_MUL_RID] THEN
    REWRITE_TAC[INT_ARITH `a - b:int = c <=> a = b + c`] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    MP_TAC(REWRITE_CONV[bignum_of_wordlist]
     `bignum_of_wordlist[word 19; word 0; word 0; word(2 EXP 63)]`) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; BIGNUM_OF_WORDLIST_EQ] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[REAL_CONGRUENCE; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; REAL_OF_NUM_MOD] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o rev o CONJUNCTS) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ASM_REWRITE_TAC[]] THEN

  (*** Deploy non-triviality ***)

  SUBGOAL_THEN `coprime(p_25519,n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P25519]; ALL_TAC] THEN
  SUBGOAL_THEN `gcd(&p_25519,&n rem &p_25519) = &1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_COPRIME_GCD; INT_COPRIME_RREM] THEN
    ASM_SIMP_TAC[GSYM num_coprime];
    ALL_TAC] THEN

  SUBGOAL_THEN
   `(&(val(word_add (word_mul f_0 (iword m00))
                    (word_mul g_0 (iword m01)):int64)) ==
     &2 pow 59 * divstep_f 590 t) (mod (&2 pow 64))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM DIMINDEX_64; GSYM IWORD_EQ] THEN
    CONV_TAC WORD_VAL_CONG_CONV THEN REWRITE_TAC[DIMINDEX_64] THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
     [INT_MUL_SYM] THEN
    ONCE_REWRITE_TAC[INTEGER_RULE
     `(m * x + n * y:int == q * z) (mod p) <=>
      (m * --x + n * --y == q * --z) (mod p)`] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_CONG_LMUL THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (INTEGER_RULE
       `(f:int == --(&1) pow 9 * df) (mod q)
        ==> p divides q /\ (f == f0) (mod p) ==> (--f0 == df) (mod p)`)) THEN
    SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN
    REWRITE_TAC[GSYM num_congruent; INT_OF_NUM_CLAUSES] THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
        TWOS_COMPLEMENT))] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[VAL_BOUND_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `abs (divstep_f 590 t) = &1` THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; GSYM MSB_VAL] THEN
  ASM_REWRITE_TAC[DIMINDEX_64; NUM_SUB_CONV `64 - 1`] THEN
  REWRITE_TAC[INT_ARITH `&2 pow 59 * x < &0 <=> x:int < &0`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN

  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN
   `&(inverse_mod p_25519 n) =
    (fsgn * (m00 * &u + m01 * &v) - ival(qu:int64) * &p_25519) rem &p_25519`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_25519:int` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(INT_ARITH
       `(&0 <= x /\ x < p) /\ (&0 <= y /\ y < p)
        ==> abs(x - y:int) < p`) THEN
      REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ; INT_POS] THEN
      REWRITE_TAC[INT_OF_NUM_LT; INVERSE_MOD_BOUND] THEN
      REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC INT_REDUCE_CONV;
      REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_REM_EQ]] THEN
    REWRITE_TAC[INTEGER_RULE
     `(x:int == y - q * p) (mod p) <=> (x == y) (mod p)`] THEN
    MATCH_MP_TAC INT_CONG_MUL_RCANCEL THEN EXISTS_TAC `&n:int` THEN
    REWRITE_TAC[GSYM num_coprime; INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `&1:int` THEN
    ASM_REWRITE_TAC[GSYM num_congruent; INVERSE_MOD_LMUL_EQ] THEN

    SUBGOAL_THEN
     `(m00 * --(&1) pow 9 * divstep_f 531 t +
       m01 * --(&1) pow 9 * divstep_g 531 t ==
       m00 * &n * &2 pow 59 * &u +
       m01 * &n * &2 pow 59 * &v) (mod &p_25519)`
    MP_TAC THENL
     [MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC INT_CONG_LMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[INT_ARITH
       `m * --(&1) pow 9 * f + n * --(&1) pow 9 * g:int =
        --(m * f + n * g)`] THEN
      REWRITE_TAC[INT_MUL_RNEG; INT_NEG_NEG]] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `(e * d:int == m0 * n * e * u + m1 * n * e * v) (mod p)
      ==> coprime(e,p) ==> (d == (m0 * u + m1 * v) * n) (mod p)`)) THEN
    REWRITE_TAC[INT_COPRIME_LPOW; GSYM num_coprime; ARITH_EQ] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[p_25519] THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (INT_ARITH
     `abs(x:int) = &1 ==> x = if x < &0 then -- &1 else &1`)) THEN
    EXPAND_TAC "fsgn" THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    INTEGER_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `!x:int. --(&p_25519) <= x /\ x < &p_25519
            ==> x rem &p_25519 = if x < &0 then x + &p_25519 else x`
  MP_TAC THENL
   [POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[INT_REM_UNIQUE] THEN
    REWRITE_TAC[p_25519] THEN
    REPEAT STRIP_TAC THEN TRY ASM_INT_ARITH_TAC THEN
    COND_CASES_TAC THEN INTEGER_TAC;
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th])] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] TWOS_COMPLEMENT)) THEN
  REWRITE_TAC[ARITH_EQ; ARITH_RULE `256 - 1 = 255`] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH
     `&p_25519:int <= &2 pow 255 /\
      --(&p_25519) <= x /\ x:int < &p_25519
      ==> --(&2 pow 255) <= x /\ x < &2 pow 255`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_25519] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE
    `2 EXP 255 <= n <=> 2 EXP (64 - 1) <= n DIV 2 EXP 192`] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
  REWRITE_TAC[GSYM DIMINDEX_64; GSYM MSB_VAL; MSB_IVAL] THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN

  ABBREV_TAC `topc <=> ival(sum_s96:int64) < &0` THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE; INT_OF_NUM_EQ;
              INT_POW_EQ_0; ARITH_EQ] THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_25519; bignum_of_wordlist] THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; REAL_OF_NUM_MOD] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
          rev o fst o chop_list 4) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let BIGNUM_INV_P25519_CORRECT = time prove
 (`!z x n pc stackpointer.
        ALL (nonoverlapping (stackpointer,208))
            [(word pc,0x143c); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0x143c) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST bignum_inv_p25519_tmc) /\
                  read RIP s = word(pc + 0x11) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read RIP s = word (pc + 0x142a) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
          (MAYCHANGE [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP;
                      R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,208)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
      ((GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_tmc] THENC
        REWRITE_CONV[BUTLAST_CLAUSES])
       `BUTLAST bignum_inv_p25519_tmc`,
       BIGNUM_INV_P25519_EXEC,
       0x11,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_tmc] THENC TRIM_LIST_CONV)
       `TRIM_LIST (17,18) bignum_inv_p25519_tmc`,
       CORE_INV_P25519_CORRECT)
      [`read RDI s`; `read RSI s`;
       `read (memory :> bytes(read RSI s,8 * 4)) s`;
       `pc + 0x11`; `stackpointer:int64`] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let BIGNUM_INV_P25519_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 256),256))
            [(word pc,LENGTH bignum_inv_p25519_tmc); (x,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word_sub stackpointer (word 256),264); (word pc,LENGTH bignum_inv_p25519_tmc)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_inv_p25519_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                    memory :> bytes(word_sub stackpointer (word 256),256)])`,
  X86_PROMOTE_RETURN_STACK_TAC bignum_inv_p25519_tmc
     BIGNUM_INV_P25519_CORRECT
      `[RBX; RBP; R12; R13; R14; R15]` 256);;

let BIGNUM_INV_P25519_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 256),256))
            [(word pc,LENGTH bignum_inv_p25519_mc); (x,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word_sub stackpointer (word 256),264); (word pc,LENGTH bignum_inv_p25519_mc)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_inv_p25519_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                    memory :> bytes(word_sub stackpointer (word 256),256)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_INV_P25519_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_inv_p25519_windows_mc = define_from_elf "bignum_inv_p25519_windows_mc"
      "x86/curve25519/bignum_inv_p25519.obj";;

let bignum_inv_p25519_windows_tmc = define_trimmed "bignum_inv_p25519_windows_tmc" bignum_inv_p25519_windows_mc;;

let BIGNUM_INV_P25519_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 272),272))
            [(word pc,LENGTH bignum_inv_p25519_windows_tmc); (x,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word_sub stackpointer (word 272),280); (word pc,LENGTH bignum_inv_p25519_windows_tmc)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_inv_p25519_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
             (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                    memory :> bytes(word_sub stackpointer (word 272),272)])`,
  WINDOWS_X86_WRAP_STACK_TAC bignum_inv_p25519_windows_tmc bignum_inv_p25519_tmc
     BIGNUM_INV_P25519_CORRECT
      `[RBX; RBP; R12; R13; R14; R15]` 256);;

let BIGNUM_INV_P25519_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 272),272))
            [(word pc,LENGTH bignum_inv_p25519_windows_mc); (x,8 * 4)] /\
        ALL (nonoverlapping (z,8 * 4))
            [(word_sub stackpointer (word 272),280); (word pc,LENGTH bignum_inv_p25519_windows_mc)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_inv_p25519_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
             (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                    memory :> bytes(word_sub stackpointer (word 272),272)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_INV_P25519_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* (SUBROUTINE_SAFEs are from generate_four_variants_of_x86_safety_specs)    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let LOCAL_WORD_DIVSTEP59_SAFE = prove
 (`exists f_events. forall e pc stackpointer.
   nonoverlapping (stackpointer,208) (word pc,0x1419)
   ==> ensures x86
        (\s. bytes_loaded s (word pc)
                  (TRIM_LIST (17,18) bignum_inv_p25519_tmc) /\
             read RIP s = word(pc + 0x4fc) /\
             read RSP s = stackpointer /\
             read events s = e)
        (\s. read RIP s = word(pc + 0x12a2) /\
             (exists e2.
                read events s = APPEND e2 e /\
                e2 = f_events pc stackpointer /\
                memaccess_inbounds e2
                    [stackpointer,192]
                    [word_add stackpointer (word 160),32]))
          (MAYCHANGE [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP;
                      R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 160),32)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  PROVE_SAFETY_SPEC_TAC CORE_INV_P25519_EXEC);;

let CORE_INV_P25519_SAFE = time prove
 (`exists f_events. forall e z x pc stackpointer.
        ALL (nonoverlapping (stackpointer,208))
            [(word pc,0x1419); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0x1419) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (TRIM_LIST (17,18) bignum_inv_p25519_tmc) /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  read events s = e)
             (\s. read RIP s = word (pc + 0x1419) /\
                  (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer /\
                         memaccess_inbounds e2
                          [x,32; z,32; stackpointer,208]
                          [z,32; stackpointer,208]))
          (MAYCHANGE [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP;
                      R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,208)])`,
  (* Prepare the safety theorem of subroutine to be used! This is necessary to
     keep introduction of metavariable in the right order. *)
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_WORD_DIVSTEP59_SAFE
      "H_DIVSTEP59_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC
    `\(z:int64) (x:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post z x pc stackpointer)
        (APPEND
          (ENUMERATEL 9 (f_ev_loop z x pc stackpointer))
            (f_ev_loop_pre z x pc stackpointer))
      :(uarch_event) list` THEN

  REPEAT META_EXISTS_TAC THEN
  STRIP_TAC (* event e *) THEN

  (* functional correctness *)
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Set up the main loop invariant ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `9` `pc + 0x4fc` `pc + 0x4fc`
   `\i s.
      read RSP s = stackpointer /\
      read (memory :> bytes64(word_add stackpointer (word 192))) s = z /\
      read (memory :> bytes64(word_add stackpointer (word 144))) s =
        word(10 - i)`
  THEN REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    (*** Initial holding of the invariant ***)

    X86_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
        ~canonicalize_pc_diff:false CORE_INV_P25519_EXEC (1--49) THEN
    CONJ_TAC THENL [WORD_ARITH_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** Main invariant proof ***)

    REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    (* bigstep *)
    (* safety *)
    USE_THEN "H_DIVSTEP59_SAFE"
      (MP_TAC o SPECL [`e:(uarch_event)list`;`pc:num`;`stackpointer:int64`]) THEN
    (* Finally turn '(forall e_stack_spill. ..) ==> ...' to
         'exists e_stack_spill. .. ==> ...' *)
    ONCE_REWRITE_TAC[GSYM LEFT_EXISTS_IMP_THM] THEN
    META_EXISTS_TAC THEN
    REWRITE_TAC[SOME_FLAGS] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    X86_BIGSTEP_TAC CORE_INV_P25519_EXEC "s1" THENL [
      BINOP_TAC THENL [ UNIFY_REFL_TAC; REFL_TAC ] THEN
      NO_TAC;
      ALL_TAC
    ] THEN

    (*** The trivial fact that we loop back ***)

    X86_STEPS_TAC CORE_INV_P25519_EXEC (2--4) THEN
    SUBGOAL_THEN
     `word_sub (word (10 - i)) (word 1):int64 = word(10 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `10 - (i + 1) = (10 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 9 ==> 1 <= 10 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(word(10 - (i + 1)):int64) = 0)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
    THENL
     [VAL_INT64_TAC `10 - (i + 1)` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i < 9` THEN ARITH_TAC;
      ALL_TAC] THEN

    X86_STEPS_TAC CORE_INV_P25519_EXEC (5--294) THEN

    (*** Finish the simulation before proceeding ***)

    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REWRITE_TAC[COND_ID]; ALL_TAC] THEN
    (* since automation of DISCHARGE_SAFETY_PROPERTY_TAC is insufficient,
       manually write the proof here *)
    SAFE_META_EXISTS_TAC allowed_vars_e THEN
    CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
    CONJ_TAC THENL [
      PURE_REWRITE_TAC[APPEND_NIL;CONJUNCT1 APPEND] THEN
      REWRITE_TAC[APPEND_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[ENUMERATEL_ADD1] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      UNIFY_F_EVENTS_TAC; ALL_TAC
    ] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    ALL_TAC
  ] THEN

  (*** Start on the tail computation, with similar divstep reasoning ***)

  REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  STRIP_EXISTS_ASSUM_TAC THEN

  USE_THEN "H_DIVSTEP59_SAFE"
      (MP_TAC o SPECL [`e:(uarch_event)list`;`pc:num`;`stackpointer:int64`]) THEN
  (* Finally turn '(forall e_stack_spill. ..) ==> ...' to
        'exists e_stack_spill. .. ==> ...' *)
  ONCE_REWRITE_TAC[GSYM LEFT_EXISTS_IMP_THM] THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  X86_BIGSTEP_TAC CORE_INV_P25519_EXEC "s1" THENL [
    BINOP_TAC THENL [ UNIFY_REFL_TAC; REFL_TAC ] THEN
    NO_TAC;
    ALL_TAC
  ] THEN

  (*** Complete all the simulation first ***)

  X86_STEPS_TAC CORE_INV_P25519_EXEC
   (2--107) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  (* since automation of DISCHARGE_SAFETY_PROPERTY_TAC is insufficient,
      manually write the proof here *)
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
  CONJ_TAC THENL [
    PURE_REWRITE_TAC[APPEND_NIL;CONJUNCT1 APPEND] THEN
    REWRITE_TAC[APPEND_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN UNIFY_F_EVENTS_TAC; ALL_TAC
  ] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let BIGNUM_INV_P25519_SAFE = time prove
 (`exists f_events. forall e z x pc stackpointer.
        ALL (nonoverlapping (stackpointer,208))
            [(word pc,0x143c); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0x143c) (z,8 * 4)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST bignum_inv_p25519_tmc) /\
                  read RIP s = word(pc + 0x11) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  read events s = e)
             (\s. read RIP s = word (pc + 0x142a) /\
                  (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer /\
                         memaccess_inbounds e2
                          [x,32; z,32; stackpointer,208]
                          [z,32; stackpointer,208]))
          (MAYCHANGE [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP;
                      R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,208)])`,
  ASSUME_CALLEE_SAFETY_TAC CORE_INV_P25519_SAFE "H_CORE_SAFE" THEN
  META_EXISTS_TAC THEN

  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `z:int64`; `x:int64`; `pc:num`; `stackpointer:int64`]
   THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "H_CORE_SAFE" (fun safe_th -> X86_SUBROUTINE_SIM_TAC
      ((GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_tmc] THENC
        REWRITE_CONV[BUTLAST_CLAUSES])
       `BUTLAST bignum_inv_p25519_tmc`,
       BIGNUM_INV_P25519_EXEC,
       0x11,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_tmc] THENC TRIM_LIST_CONV)
       `TRIM_LIST (17,18) bignum_inv_p25519_tmc`,
       safe_th)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`;
       `pc + 0x11`; `stackpointer:int64`] 1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_INV_P25519_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z x pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 256),256))
        [word pc,LENGTH bignum_inv_p25519_tmc; x,8 * 4] /\
        ALL (nonoverlapping (z,8 * 4))
        [word_sub stackpointer (word 256),264;
         word pc,LENGTH bignum_inv_p25519_tmc]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_inv_p25519_tmc /\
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
                      e2 =
                      f_events x z pc (word_sub stackpointer (word 256))
                      returnaddress /\
                      memaccess_inbounds e2
                      [x,32; z,32; word_sub stackpointer (word 256),264]
                      [z,32; word_sub stackpointer (word 256),256]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 4);
              memory :> bytes (word_sub stackpointer (word 256),256)])`,
  X86_PROMOTE_RETURN_STACK_TAC bignum_inv_p25519_tmc
    BIGNUM_INV_P25519_SAFE
      `[RBX; RBP; R12; R13; R14; R15]` 256 THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_INV_P25519_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z x pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 256),256))
        [word pc,LENGTH bignum_inv_p25519_mc; x,8 * 4] /\
        ALL (nonoverlapping (z,8 * 4))
        [word_sub stackpointer (word 256),264;
         word pc,LENGTH bignum_inv_p25519_mc]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_inv_p25519_mc /\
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
                      e2 =
                      f_events x z pc (word_sub stackpointer (word 256))
                      returnaddress /\
                      memaccess_inbounds e2
                      [x,32; z,32; word_sub stackpointer (word 256),264]
                      [z,32; word_sub stackpointer (word 256),256]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 4);
              memory :> bytes (word_sub stackpointer (word 256),256)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_INV_P25519_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_INV_P25519_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z x pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 272),272))
        [word pc,LENGTH bignum_inv_p25519_windows_tmc; x,8 * 4] /\
        ALL (nonoverlapping (z,8 * 4))
        [word_sub stackpointer (word 272),280;
         word pc,LENGTH bignum_inv_p25519_windows_tmc]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_inv_p25519_windows_tmc /\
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
                      e2 =
                      f_events x z pc (word_sub stackpointer (word 272))
                      returnaddress /\
                      memaccess_inbounds e2
                      [x,32; z,32; word_sub stackpointer (word 272),280]
                      [z,32; word_sub stackpointer (word 272),272]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 4);
              memory :> bytes (word_sub stackpointer (word 272),272)])`,
  WINDOWS_X86_WRAP_STACK_TAC bignum_inv_p25519_windows_tmc bignum_inv_p25519_tmc
    BIGNUM_INV_P25519_SAFE
      `[RBX; RBP; R12; R13; R14; R15]` 256 THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_INV_P25519_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z x pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 272),272))
        [word pc,LENGTH bignum_inv_p25519_windows_mc; x,8 * 4] /\
        ALL (nonoverlapping (z,8 * 4))
        [word_sub stackpointer (word 272),280;
         word pc,LENGTH bignum_inv_p25519_windows_mc]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_inv_p25519_windows_mc /\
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
                      e2 =
                      f_events x z pc (word_sub stackpointer (word 272))
                      returnaddress /\
                      memaccess_inbounds e2
                      [x,32; z,32; word_sub stackpointer (word 272),280]
                      [z,32; word_sub stackpointer (word 272),272]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 4);
              memory :> bytes (word_sub stackpointer (word 272),272)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_INV_P25519_NOIBT_WINDOWS_SUBROUTINE_SAFE));;