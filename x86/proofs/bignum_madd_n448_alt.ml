(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiply-add modulo n_448, the order of the edwards448 basepoint.       *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/curve448/bignum_madd_n448_alt.o";;
 ****)

let bignum_madd_n448_alt_mc =
  define_assert_from_elf "bignum_madd_n448_alt_mc" "x86/curve448/bignum_madd_n448_alt.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x38;  (* SUB (% rsp) (Imm8 (word 56)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x23;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,0))) *)
  0x48; 0x03; 0x01;        (* ADD (% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x63; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,8))) *)
  0x48; 0x03; 0x41; 0x08;  (* ADD (% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x23;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,0))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x63; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,16))) *)
  0x48; 0x03; 0x41; 0x10;  (* ADD (% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x63; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,8))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x23;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,0))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x63; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,24))) *)
  0x48; 0x03; 0x41; 0x18;  (* ADD (% rax) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x63; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,16))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x63; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,8))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x23;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,0))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x63; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,32))) *)
  0x48; 0x03; 0x41; 0x20;  (* ADD (% rax) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x63; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,24))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x63; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,16))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x63; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,8))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x23;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,0))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x63; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,40))) *)
  0x48; 0x03; 0x41; 0x28;  (* ADD (% rax) (Memop Quadword (%% (rcx,40))) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x63; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,32))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x63; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,24))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x63; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,16))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x63; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,8))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x23;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,0))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x63; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,48))) *)
  0x48; 0x03; 0x41; 0x30;  (* ADD (% rax) (Memop Quadword (%% (rcx,48))) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x63; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,40))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x63; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,32))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x63; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,24))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x63; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,16))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x63; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,8))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x23;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,0))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x74; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r14) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x63; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,48))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x63; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,40))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x63; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,32))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x63; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,24))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x63; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,16))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x63; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,8))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x63; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,48))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x63; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,40))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x63; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,32))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x63; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,24))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x63; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,16))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x63; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,48))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x63; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,40))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x63; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,32))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x63; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,24))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x63; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,48))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x63; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,40))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x63; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,32))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x63; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,48))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x63; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,40))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x63; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rbx,48))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0xb8; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rax) (Imm64 (word 8222717178795715636)) *)
  0x49; 0xf7; 0xe5;        (* MUL2 (% rdx,% rax) (% r13) *)
  0x49; 0x89; 0xc6;        (* MOV (% r14) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0xb8; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rax) (Imm64 (word 8812689281721680555)) *)
  0x49; 0xf7; 0xe5;        (* MUL2 (% rdx,% rax) (% r13) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rax) (Imm64 (word 17205037938319500735)) *)
  0x49; 0xf7; 0xe5;        (* MUL2 (% rdx,% rax) (% r13) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xb8; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8805380184)) *)
  0x49; 0xf7; 0xe5;        (* MUL2 (% rdx,% rax) (% r13) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x74; 0x24; 0x30;
                           (* ADD (% r14) (Memop Quadword (%% (rsp,48))) *)
  0x49; 0x11; 0xdf;        (* ADC (% r15) (% rbx) *)
  0x49; 0x11; 0xe8;        (* ADC (% r8) (% rbp) *)
  0x49; 0x11; 0xc9;        (* ADC (% r9) (% rcx) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0xbb; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rbx) (Imm64 (word 8222717178795715636)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xbd; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rbp) (Imm64 (word 8812689281721680555)) *)
  0x48; 0x21; 0xc5;        (* AND (% rbp) (% rax) *)
  0x48; 0xb9; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rcx) (Imm64 (word 17205037938319500735)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xba; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 8805380184)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x49; 0x01; 0xde;        (* ADD (% r14) (% rbx) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0x49; 0x11; 0xc8;        (* ADC (% r8) (% rcx) *)
  0x49; 0x11; 0xc1;        (* ADC (% r9) (% rax) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rax) (Imm64 (word 8222717178795715636)) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x49; 0x89; 0xc5;        (* MOV (% r13) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0xb8; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rax) (Imm64 (word 8812689281721680555)) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rax) (Imm64 (word 17205037938319500735)) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xb8; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8805380184)) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x6c; 0x24; 0x28;
                           (* ADD (% r13) (Memop Quadword (%% (rsp,40))) *)
  0x49; 0x11; 0xde;        (* ADC (% r14) (% rbx) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0x49; 0x11; 0xc8;        (* ADC (% r8) (% rcx) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0xbb; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rbx) (Imm64 (word 8222717178795715636)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xbd; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rbp) (Imm64 (word 8812689281721680555)) *)
  0x48; 0x21; 0xc5;        (* AND (% rbp) (% rax) *)
  0x48; 0xb9; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rcx) (Imm64 (word 17205037938319500735)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xba; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 8805380184)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x49; 0x01; 0xdd;        (* ADD (% r13) (% rbx) *)
  0x49; 0x11; 0xee;        (* ADC (% r14) (% rbp) *)
  0x49; 0x11; 0xcf;        (* ADC (% r15) (% rcx) *)
  0x49; 0x11; 0xc0;        (* ADC (% r8) (% rax) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rax) (Imm64 (word 8222717178795715636)) *)
  0x49; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% r11) *)
  0x49; 0x89; 0xc4;        (* MOV (% r12) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0xb8; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rax) (Imm64 (word 8812689281721680555)) *)
  0x49; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% r11) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rax) (Imm64 (word 17205037938319500735)) *)
  0x49; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% r11) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xb8; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8805380184)) *)
  0x49; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% r11) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x64; 0x24; 0x20;
                           (* ADD (% r12) (Memop Quadword (%% (rsp,32))) *)
  0x49; 0x11; 0xdd;        (* ADC (% r13) (% rbx) *)
  0x49; 0x11; 0xee;        (* ADC (% r14) (% rbp) *)
  0x49; 0x11; 0xcf;        (* ADC (% r15) (% rcx) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0xbb; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rbx) (Imm64 (word 8222717178795715636)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xbd; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rbp) (Imm64 (word 8812689281721680555)) *)
  0x48; 0x21; 0xc5;        (* AND (% rbp) (% rax) *)
  0x48; 0xb9; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rcx) (Imm64 (word 17205037938319500735)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xba; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 8805380184)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x49; 0x01; 0xdc;        (* ADD (% r12) (% rbx) *)
  0x49; 0x11; 0xed;        (* ADC (% r13) (% rbp) *)
  0x49; 0x11; 0xce;        (* ADC (% r14) (% rcx) *)
  0x49; 0x11; 0xc7;        (* ADC (% r15) (% rax) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rax) (Imm64 (word 8222717178795715636)) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x89; 0xc3;        (* MOV (% r11) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0xb8; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rax) (Imm64 (word 8812689281721680555)) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rax) (Imm64 (word 17205037938319500735)) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xb8; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8805380184)) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x5c; 0x24; 0x18;
                           (* ADD (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x49; 0x11; 0xdc;        (* ADC (% r12) (% rbx) *)
  0x49; 0x11; 0xed;        (* ADC (% r13) (% rbp) *)
  0x49; 0x11; 0xce;        (* ADC (% r14) (% rcx) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0xbb; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rbx) (Imm64 (word 8222717178795715636)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xbd; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rbp) (Imm64 (word 8812689281721680555)) *)
  0x48; 0x21; 0xc5;        (* AND (% rbp) (% rax) *)
  0x48; 0xb9; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rcx) (Imm64 (word 17205037938319500735)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xba; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 8805380184)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x49; 0x01; 0xdb;        (* ADD (% r11) (% rbx) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x49; 0x11; 0xcd;        (* ADC (% r13) (% rcx) *)
  0x49; 0x11; 0xc6;        (* ADC (% r14) (% rax) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rax) (Imm64 (word 8222717178795715636)) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x89; 0xc2;        (* MOV (% r10) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0xb8; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rax) (Imm64 (word 8812689281721680555)) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rax) (Imm64 (word 17205037938319500735)) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xb8; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8805380184)) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x54; 0x24; 0x10;
                           (* ADD (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x49; 0x11; 0xcd;        (* ADC (% r13) (% rcx) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0xbb; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rbx) (Imm64 (word 8222717178795715636)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xbd; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rbp) (Imm64 (word 8812689281721680555)) *)
  0x48; 0x21; 0xc5;        (* AND (% rbp) (% rax) *)
  0x48; 0xb9; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rcx) (Imm64 (word 17205037938319500735)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xba; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 8805380184)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x49; 0x01; 0xda;        (* ADD (% r10) (% rbx) *)
  0x49; 0x11; 0xeb;        (* ADC (% r11) (% rbp) *)
  0x49; 0x11; 0xcc;        (* ADC (% r12) (% rcx) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rax) (Imm64 (word 8222717178795715636)) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0xb8; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rax) (Imm64 (word 8812689281721680555)) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rax) (Imm64 (word 17205037938319500735)) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xb8; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8805380184)) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x4c; 0x24; 0x08;
                           (* ADD (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0x49; 0x11; 0xeb;        (* ADC (% r11) (% rbp) *)
  0x49; 0x11; 0xcc;        (* ADC (% r12) (% rcx) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0xbb; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rbx) (Imm64 (word 8222717178795715636)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xbd; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rbp) (Imm64 (word 8812689281721680555)) *)
  0x48; 0x21; 0xc5;        (* AND (% rbp) (% rax) *)
  0x48; 0xb9; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rcx) (Imm64 (word 17205037938319500735)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xba; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 8805380184)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x49; 0x01; 0xd9;        (* ADD (% r9) (% rbx) *)
  0x49; 0x11; 0xea;        (* ADC (% r10) (% rbp) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rax) (Imm64 (word 8222717178795715636)) *)
  0x49; 0xf7; 0xe7;        (* MUL2 (% rdx,% rax) (% r15) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0xb8; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rax) (Imm64 (word 8812689281721680555)) *)
  0x49; 0xf7; 0xe7;        (* MUL2 (% rdx,% rax) (% r15) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rax) (Imm64 (word 17205037938319500735)) *)
  0x49; 0xf7; 0xe7;        (* MUL2 (% rdx,% rax) (% r15) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xb8; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8805380184)) *)
  0x49; 0xf7; 0xe7;        (* MUL2 (% rdx,% rax) (% r15) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x04; 0x24;  (* ADD (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0x49; 0x11; 0xea;        (* ADC (% r10) (% rbp) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0xbb; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rbx) (Imm64 (word 8222717178795715636)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xbd; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rbp) (Imm64 (word 8812689281721680555)) *)
  0x48; 0x21; 0xc5;        (* AND (% rbp) (% rax) *)
  0x48; 0xb9; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rcx) (Imm64 (word 17205037938319500735)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xba; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 8805380184)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x49; 0x01; 0xd8;        (* ADD (% r8) (% rbx) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x49; 0x11; 0xca;        (* ADC (% r10) (% rcx) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xf1;        (* MOV (% rcx) (% r14) *)
  0x48; 0xc1; 0xe9; 0x3e;  (* SHR (% rcx) (Imm8 (word 62)) *)
  0x48; 0xb8; 0x0d; 0xbb; 0xa7; 0x54; 0x6d; 0x3d; 0x87; 0xdc;
                           (* MOV (% rax) (Imm64 (word 15890737349981092621)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x89; 0xc3;        (* MOV (% rbx) (% rax) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xaa; 0x70; 0x3a; 0x72; 0x8d; 0x3d; 0x93; 0xde;
                           (* MOV (% rax) (Imm64 (word 16038230375712583850)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
  0x48; 0xb8; 0x6f; 0xc9; 0x29; 0x51; 0xb6; 0x24; 0xb1; 0x3b;
                           (* MOV (% rax) (Imm64 (word 4301259484579875183)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd7;        (* MOV (% r15) (% rdx) *)
  0x48; 0xb8; 0x16; 0xdc; 0x35; 0x83; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 2201345046)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0xc1; 0xe6; 0x02;  (* SHL (% r14) (Imm8 (word 2)) *)
  0x49; 0xc1; 0xee; 0x02;  (* SHR (% r14) (Imm8 (word 2)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x4c; 0x11; 0xcd;        (* ADC (% rbp) (% r9) *)
  0x4c; 0x11; 0xd6;        (* ADC (% rsi) (% r10) *)
  0x4d; 0x11; 0xdf;        (* ADC (% r15) (% r11) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x49; 0xb8; 0x0d; 0xbb; 0xa7; 0x54; 0x6d; 0x3d; 0x87; 0xdc;
                           (* MOV (% r8) (Imm64 (word 15890737349981092621)) *)
  0x49; 0x01; 0xd8;        (* ADD (% r8) (% rbx) *)
  0x49; 0xb9; 0xaa; 0x70; 0x3a; 0x72; 0x8d; 0x3d; 0x93; 0xde;
                           (* MOV (% r9) (Imm64 (word 16038230375712583850)) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x49; 0xba; 0x6f; 0xc9; 0x29; 0x51; 0xb6; 0x24; 0xb1; 0x3b;
                           (* MOV (% r10) (Imm64 (word 4301259484579875183)) *)
  0x49; 0x11; 0xf2;        (* ADC (% r10) (% rsi) *)
  0x49; 0xbb; 0x16; 0xdc; 0x35; 0x83; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Imm64 (word 2201345046)) *)
  0x4d; 0x11; 0xfb;        (* ADC (% r11) (% r15) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xc0;
                           (* MOV (% rdx) (Imm64 (word 13835058055282163712)) *)
  0x4c; 0x11; 0xf2;        (* ADC (% rdx) (% r14) *)
  0x49; 0x0f; 0x42; 0xd8;  (* CMOVB (% rbx) (% r8) *)
  0x49; 0x0f; 0x42; 0xe9;  (* CMOVB (% rbp) (% r9) *)
  0x49; 0x0f; 0x42; 0xf2;  (* CMOVB (% rsi) (% r10) *)
  0x4d; 0x0f; 0x42; 0xfb;  (* CMOVB (% r15) (% r11) *)
  0x4c; 0x0f; 0x42; 0xe0;  (* CMOVB (% r12) (% rax) *)
  0x4c; 0x0f; 0x42; 0xe9;  (* CMOVB (% r13) (% rcx) *)
  0x4c; 0x0f; 0x42; 0xf2;  (* CMOVB (% r14) (% rdx) *)
  0x48; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rbp) *)
  0x48; 0x89; 0x77; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rsi) *)
  0x4c; 0x89; 0x7f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r15) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x4c; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r14) *)
  0x48; 0x83; 0xc4; 0x38;  (* ADD (% rsp) (Imm8 (word 56)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let bignum_madd_n448_alt_tmc = define_trimmed "bignum_madd_n448_alt_tmc" bignum_madd_n448_alt_mc;;

let BIGNUM_MADD_N448_ALT_EXEC = X86_MK_CORE_EXEC_RULE bignum_madd_n448_alt_tmc;;


(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let n_448 = new_definition `n_448 = 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas and tactics for the reduction steps. A step folds the top digit h  *)
(* of the 7-digit state [m0;...;m6] (h = m6) into the next digit w and the   *)
(* rest of the state using 2^448 == 4 * c (mod n_448), c = 2^446 - n_448,    *)
(* forming B + 2^448 * cf = [w;m0;...;m5] + h * 4 * c, and then adding       *)
(* 4 * c to the bottom 5 digits of B if cf.                                  *)
(* ------------------------------------------------------------------------- *)

let VAL_WORD_AND_MASK = prove
 (`(!b k. val(word_and (word k) (word_neg(word(bitval b))):int64) =
          bitval b * k MOD 2 EXP 64) /\
   (!b k. val(word_and (word_neg(word(bitval b))) (word k):int64) =
          bitval b * k MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; WORD_NEG_0; WORD_AND_0;
              VAL_WORD_0] THEN
  REWRITE_TAC[WORD_BLAST `word_and (x:int64) (word_neg(word 1)) = x /\
                          word_and (word_neg(word 1)) (x:int64) = x`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64]);;

let N448_FOLD_LEMMA = prove
 (`!l t b blo bhi clo cf cc k.
        l < 2 EXP 448 /\ t < 2 EXP 290 /\ k < 2 EXP 226 /\
        b = blo + 2 EXP 320 * bhi /\ blo < 2 EXP 320 /\
        b + 2 EXP 448 * bitval cf = l + t /\
        clo + 2 EXP 320 * bitval cc = blo + bitval cf * k
        ==> clo + 2 EXP 320 * bhi + 2 EXP 448 * bitval cf =
            l + t + bitval cf * k`,
  REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `cf:bool` THEN BOOL_CASES_TAC `cc:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC);;

let N448_CONG_STEP = prove
 (`!a q (w:int64) m l.
        a + 4 * q * n_448 = val w + 2 EXP 64 * m
        ==> (m == bignum_of_wordlist l) (mod n_448)
            ==> (a == bignum_of_wordlist (CONS w l)) (mod n_448)`,
  REWRITE_TAC[bignum_of_wordlist] THEN NUMBER_TAC);;

(*** Simulate one step (MULX or MUL form) from the start of the current
 *** simulation, with state digits named by mns and next digit wn, leaving
 *** new + 4 * (val m6 + bitval cf) * n_448 = val w + 2^64 * [m0;...;m6]
 ***)

let N448_LAZY_STEP_TAC execth mulx mns wn =
  let muls,tadds,tws,bch,cch =
    if mulx then [2;3;5;7],[4;6;8;9],[2;4;6;8;9],(10--16),(25--29)
    else [2;6;11;16],[7;8;12;13;17;18],[2;7;12;17;18],(19--25),(35--39) in
  let tend = last tadds and len = last cch and bl = last bch in
  let sn i = "sum_s" ^ string_of_int i
  and cn i = "carry_s" ^ string_of_int i in
  let wl l = "bignum_of_wordlist[" ^ String.concat ";" l ^ "]" in
  let twords = wl (("mullo_s" ^ string_of_int (hd tws)) :: map sn (tl tws))
  and bwords = wl (map sn bch)
  and blo = wl (map sn (butlast(butlast bch)))
  and bhi = wl (map sn [bl-1; bl])
  and cwords = wl (map sn cch)
  and nwords = wl (map sn cch @ map sn [bl-1; bl])
  and mlo = wl (map (fun s -> "(" ^ s ^ ":int64)") (butlast mns))
  and mall = wl (map (fun s -> "(" ^ s ^ ":int64)") mns)
  and h = "(" ^ last mns ^ ":int64)"
  and w = "(" ^ wn ^ ":int64)"
  and cf = cn bl and cc = cn len
  and kk = "0x20cd77058eec492d944a725bf7a4cf635c8e9c2ab721cf5b5529eec34" in
  let tm s = parse_term s in
  let tfact = tm(twords ^ " = val " ^ h ^ " * " ^ kk)
  and bfact = tm(bwords ^ " + 2 EXP 448 * bitval " ^ cf ^ " = (val " ^ w ^
                 " + 2 EXP 64 * " ^ mlo ^ ") + " ^ twords)
  and cfact = tm(cwords ^ " + 2 EXP 320 * bitval " ^ cc ^ " = " ^ blo ^
                 " + bitval " ^ cf ^ " * " ^ kk)
  and lemma_inst = map tm
   ["val " ^ w ^ " + 2 EXP 64 * " ^ mlo; twords; bwords; blo; bhi; cwords;
    cf ^ ":bool"; cc ^ ":bool"; kk]
  and final = tm(nwords ^ " + 4 * (val " ^ h ^ " + bitval " ^ cf ^
                 ") * n_448 = val " ^ w ^ " + 2 EXP 64 * " ^ mall)
  and tlhs = tm twords in
  X86_ACCSTEPS_TAC execth (sort (<) (muls @ tadds)) (1--tend) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
  SUBGOAL_THEN tfact ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`320`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        filter (is_ratconst o rand o concl) o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  X86_ACCSTEPS_TAC execth (bch @ cch) ((tend+1)--len) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_AND_MASK]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_RED_CONV ORELSEC NUM_EXP_CONV))) THEN
  SUBGOAL_THEN bfact ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES;
                bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN cfact ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES;
                bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE o
      map (CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM REAL_OF_NUM_MUL])))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  MP_TAC(SPECL lemma_inst N448_FOLD_LEMMA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_CLAUSES;
                  bignum_of_wordlist] THEN BOUNDER_TAC[];
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = tlhs
        then SUBST1_TAC th else NO_TAC) THEN
      MP_TAC(ISPEC (tm h) VAL_BOUND_64) THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_CLAUSES;
                  bignum_of_wordlist] THEN BOUNDER_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN final ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in
      is_eq c &&
      (can (find_term ((=) (tm(cf ^ ":bool")))) c || lhand c = tlhs)))) THEN
    REWRITE_TAC[bignum_of_wordlist; n_448] THEN ARITH_TAC;
    ALL_TAC];;

(*** After ENSURES_FINAL_STATE_TAC, deduce the congruence for the new state
 *** from the step equation and the congruence for the old one (trivial if
 *** the old state digits are literally the right ones, the first step).
 ***)

let N448_CONG_STEP_TAC mns wn first =
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP N448_CONG_STEP o check (fun th ->
    can (term_match [] `(a:num) + 4 * (q:num) * n_448 = (b:num)`)
        (concl th))) THEN
  (if first then REWRITE_TAC[CONG_REFL] else ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The final reduction of a 7-digit state [d0;...;d6] modulo n_448, as in    *)
(* bignum_madd_n448[_alt] (k = 0) and bignum_mod_n448 (k = 1, after the      *)
(* reload of z), ending after instruction k + 56 + extra.                    *)
(* ------------------------------------------------------------------------- *)

let N448_FINAL_TAC execth k extra =
  let sn i = "sum_s" ^ string_of_int (k + i)
  and cn i = "carry_s" ^ string_of_int (k + i)
  and ml i = "mullo_s" ^ string_of_int (k + i) in
  let tm s = parse_term s in
  let tword = tm("bignum_of_wordlist[" ^ ml 4 ^ ";" ^ sn 9 ^ ";" ^
                 sn 14 ^ ";" ^ sn 19 ^ "]")
  and vlist = "[" ^ String.concat ";" (map sn (22--28)) ^ "]"
  and wcarry = tm(cn 42 ^ ":bool") in
  let vword = tm("bignum_of_wordlist" ^ vlist) in
  let qtm = `&(val(word_ushr (d6:int64) 62)):real` in
  X86_ACCSTEPS_TAC execth (map (fun i -> k + i) [4;8;9;10;13;14;15;18;19])
                   (1--(k+19)) THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`(&):num->real`,tword),
                      mk_binop `( * ):real->real->real` qtm
                       `&13818066809895115352007386748515426880336692474882178609894547503885:real`))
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
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a + b * (c + d * (e + f * (g + h * &0))):real = x
    ==> a = x - b * c - b * d * e - b * d * f * g`) o
   REWRITE_RULE[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] o
   check (is_eq o concl)) THEN
  X86_ACCSTEPS_TAC execth (map (fun i -> k + i) (22--28))
                   ((k+20)--(k+28)) THEN
  SUBGOAL_THEN
   `&(val(word_ushr (word_shl (d6:int64) 2) 2)):real =
    &(val d6) - &2 pow 62 * &(val(word_ushr d6 62))`
  ASSUME_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`(&):num->real`,vword),
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]) -
      &(val(word_ushr (d6:int64) 62)) * &n_448`))
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]):real =
      &(bignum_of_wordlist
        [d0;d1;d2;d3;d4;d5;word_ushr (word_shl d6 2) 2]) +
      &2 pow 446 * &(val(word_ushr (d6:int64) 62))`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = mk_comb(`(&):num->real`,
                                   mk_comb(`val:int64->num`,
                                           mk_var(ml 4,`:int64`)))
      then REWRITE_TAC[th] else NO_TAC) THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = mk_comb(`(&):num->real`,
                                   mk_comb(`val:int64->num`,
                                           mk_var(ml 4,`:int64`)))
      then ALL_TAC else NO_TAC)] THEN
  ABBREV_TAC (mk_eq(`v:num`,vword)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `v < 2 * n_448` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]):real =
      &(bignum_of_wordlist
        [d0;d1;d2;d3;d4;d5;word_ushr (word_shl d6 2) 2]) +
      &2 pow 446 * &(val(word_ushr (d6:int64) 62))`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_CLAUSES] THEN
  DISCH_TAC THEN
  X86_ACCSTEPS_TAC execth (map (fun i -> k + i) [30;32;34;36;38;40;42])
                   ((k+29)--(k+42)) THEN
  SUBGOAL_THEN (mk_iff(wcarry,`n_448 <= v`)) ASSUME_TAC THENL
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
  X86_STEPS_TAC execth ((k+43)--(k+56+extra)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC ("s" ^ string_of_int(k+56+extra)) THEN
  UNDISCH_TAC
   `v + val (word_ushr (d6:int64) 62) * n_448 =
    bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD] THEN
  MP_TAC(SPECL [`v:num`; `n_448`] MOD_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN
  ASM_CASES_TAC `n_448 <= v` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  EXPAND_TAC "v" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[n_448] THEN REAL_ARITH_TAC;;

let BIGNUM_MADD_N448_ALT_CORRECT = time prove
 (`!z x m y n c r pc stackpointer.
      ALL (nonoverlapping (stackpointer,56))
          [(word pc,2534); (z,8 * 7); (x,8 * 7); (y,8 * 7); (c,8 * 7)] /\
      nonoverlapping (z,8 * 7) (word pc,2534)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) (BUTLAST bignum_madd_n448_alt_tmc) /\
                read RIP s = word(pc + 14) /\
                read RSP s = stackpointer /\
                C_ARGUMENTS [z; x; y; c] s /\
                bignum_from_memory (x,7) s = m /\
                bignum_from_memory (y,7) s = n /\
                bignum_from_memory (c,7) s = r)
           (\s. read RIP s = word (pc + 2519) /\
                bignum_from_memory (z,7) s = (m * n + r) MOD n_448)
          (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                      R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(stackpointer,56)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `m:num`; `y:int64`; `n:num`;
    `c:int64`; `r:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** The multiply-add x * y + c, low half on the stack ***)

  ENSURES_SEQUENCE_TAC `pc + 999`
   `\s. read RSP s = stackpointer /\
        read RDI s = z /\
        bignum_of_wordlist
         [read (memory :> bytes64 (stackpointer)) s;
          read (memory :> bytes64 (word_add stackpointer (word 8))) s;
          read (memory :> bytes64 (word_add stackpointer (word 16))) s;
          read (memory :> bytes64 (word_add stackpointer (word 24))) s;
          read (memory :> bytes64 (word_add stackpointer (word 32))) s;
          read (memory :> bytes64 (word_add stackpointer (word 40))) s;
          read (memory :> bytes64 (word_add stackpointer (word 48))) s;
          read R15 s;
          read R8 s;
          read R9 s;
          read R10 s;
          read R11 s;
          read R12 s;
          read R13 s] =
         m * n + r` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "x_" `read(memory :> bytes(x,8 * 7)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "y_" `read(memory :> bytes(y,8 * 7)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "c_" `read(memory :> bytes(c,8 * 7)) s0` THEN
    X86_ACCSTEPS_TAC BIGNUM_MADD_N448_ALT_EXEC (1--276) (1--276) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`896`; `&0:real`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n"; "r"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"; "r"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** Names for the digits of the product, low l0..l6, high h0..h6 ***)

  GHOST_INTRO_TAC `l0:int64` `read (memory :> bytes64 (stackpointer))` THEN
  GHOST_INTRO_TAC `l1:int64` `read (memory :> bytes64 (word_add stackpointer (word 8)))` THEN
  GHOST_INTRO_TAC `l2:int64` `read (memory :> bytes64 (word_add stackpointer (word 16)))` THEN
  GHOST_INTRO_TAC `l3:int64` `read (memory :> bytes64 (word_add stackpointer (word 24)))` THEN
  GHOST_INTRO_TAC `l4:int64` `read (memory :> bytes64 (word_add stackpointer (word 32)))` THEN
  GHOST_INTRO_TAC `l5:int64` `read (memory :> bytes64 (word_add stackpointer (word 40)))` THEN
  GHOST_INTRO_TAC `l6:int64` `read (memory :> bytes64 (word_add stackpointer (word 48)))` THEN
  GHOST_INTRO_TAC `h0:int64` `read R15` THEN
  GHOST_INTRO_TAC `h1:int64` `read R8` THEN
  GHOST_INTRO_TAC `h2:int64` `read R9` THEN
  GHOST_INTRO_TAC `h3:int64` `read R10` THEN
  GHOST_INTRO_TAC `h4:int64` `read R11` THEN
  GHOST_INTRO_TAC `h5:int64` `read R12` THEN
  GHOST_INTRO_TAC `h6:int64` `read R13` THEN
  GLOBALIZE_PRECONDITION_TAC THEN

  (*** Reduction step 1, folding in l6 ***)

  ENSURES_SEQUENCE_TAC `pc + 1180`
   `\s. read RSP s = stackpointer /\
        read RDI s = z /\
        read (memory :> bytes64 (stackpointer)) s = l0 /\
        read (memory :> bytes64 (word_add stackpointer (word 8))) s = l1 /\
        read (memory :> bytes64 (word_add stackpointer (word 16))) s = l2 /\
        read (memory :> bytes64 (word_add stackpointer (word 24))) s = l3 /\
        read (memory :> bytes64 (word_add stackpointer (word 32))) s = l4 /\
        read (memory :> bytes64 (word_add stackpointer (word 40))) s = l5 /\
        (bignum_of_wordlist
          [read R14 s; read R15 s; read R8 s; read R9 s; read R10 s; read R11 s; read R12 s] ==
         bignum_of_wordlist[l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_ALT_EXEC false ["h0";"h1";"h2";"h3";"h4";"h5";"h6"] "l6" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC ["h0";"h1";"h2";"h3";"h4";"h5";"h6"] "l6" true;
    ALL_TAC] THEN

  (*** Reduction step 2, folding in l5 ***)

  ENSURES_SEQUENCE_TAC `pc + 1361`
   `\s. read RSP s = stackpointer /\
        read RDI s = z /\
        read (memory :> bytes64 (stackpointer)) s = l0 /\
        read (memory :> bytes64 (word_add stackpointer (word 8))) s = l1 /\
        read (memory :> bytes64 (word_add stackpointer (word 16))) s = l2 /\
        read (memory :> bytes64 (word_add stackpointer (word 24))) s = l3 /\
        read (memory :> bytes64 (word_add stackpointer (word 32))) s = l4 /\
        (bignum_of_wordlist
          [read R13 s; read R14 s; read R15 s; read R8 s; read R9 s; read R10 s; read R11 s] ==
         bignum_of_wordlist[l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read R14` THEN
    GHOST_INTRO_TAC `m1:int64` `read R15` THEN
    GHOST_INTRO_TAC `m2:int64` `read R8` THEN
    GHOST_INTRO_TAC `m3:int64` `read R9` THEN
    GHOST_INTRO_TAC `m4:int64` `read R10` THEN
    GHOST_INTRO_TAC `m5:int64` `read R11` THEN
    GHOST_INTRO_TAC `m6:int64` `read R12` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_ALT_EXEC false ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l5" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l5" false;
    ALL_TAC] THEN

  (*** Reduction step 3, folding in l4 ***)

  ENSURES_SEQUENCE_TAC `pc + 1542`
   `\s. read RSP s = stackpointer /\
        read RDI s = z /\
        read (memory :> bytes64 (stackpointer)) s = l0 /\
        read (memory :> bytes64 (word_add stackpointer (word 8))) s = l1 /\
        read (memory :> bytes64 (word_add stackpointer (word 16))) s = l2 /\
        read (memory :> bytes64 (word_add stackpointer (word 24))) s = l3 /\
        (bignum_of_wordlist
          [read R12 s; read R13 s; read R14 s; read R15 s; read R8 s; read R9 s; read R10 s] ==
         bignum_of_wordlist[l4;l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read R13` THEN
    GHOST_INTRO_TAC `m1:int64` `read R14` THEN
    GHOST_INTRO_TAC `m2:int64` `read R15` THEN
    GHOST_INTRO_TAC `m3:int64` `read R8` THEN
    GHOST_INTRO_TAC `m4:int64` `read R9` THEN
    GHOST_INTRO_TAC `m5:int64` `read R10` THEN
    GHOST_INTRO_TAC `m6:int64` `read R11` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_ALT_EXEC false ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l4" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l4" false;
    ALL_TAC] THEN

  (*** Reduction step 4, folding in l3 ***)

  ENSURES_SEQUENCE_TAC `pc + 1723`
   `\s. read RSP s = stackpointer /\
        read RDI s = z /\
        read (memory :> bytes64 (stackpointer)) s = l0 /\
        read (memory :> bytes64 (word_add stackpointer (word 8))) s = l1 /\
        read (memory :> bytes64 (word_add stackpointer (word 16))) s = l2 /\
        (bignum_of_wordlist
          [read R11 s; read R12 s; read R13 s; read R14 s; read R15 s; read R8 s; read R9 s] ==
         bignum_of_wordlist[l3;l4;l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read R12` THEN
    GHOST_INTRO_TAC `m1:int64` `read R13` THEN
    GHOST_INTRO_TAC `m2:int64` `read R14` THEN
    GHOST_INTRO_TAC `m3:int64` `read R15` THEN
    GHOST_INTRO_TAC `m4:int64` `read R8` THEN
    GHOST_INTRO_TAC `m5:int64` `read R9` THEN
    GHOST_INTRO_TAC `m6:int64` `read R10` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_ALT_EXEC false ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l3" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l3" false;
    ALL_TAC] THEN

  (*** Reduction step 5, folding in l2 ***)

  ENSURES_SEQUENCE_TAC `pc + 1904`
   `\s. read RSP s = stackpointer /\
        read RDI s = z /\
        read (memory :> bytes64 (stackpointer)) s = l0 /\
        read (memory :> bytes64 (word_add stackpointer (word 8))) s = l1 /\
        (bignum_of_wordlist
          [read R10 s; read R11 s; read R12 s; read R13 s; read R14 s; read R15 s; read R8 s] ==
         bignum_of_wordlist[l2;l3;l4;l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read R11` THEN
    GHOST_INTRO_TAC `m1:int64` `read R12` THEN
    GHOST_INTRO_TAC `m2:int64` `read R13` THEN
    GHOST_INTRO_TAC `m3:int64` `read R14` THEN
    GHOST_INTRO_TAC `m4:int64` `read R15` THEN
    GHOST_INTRO_TAC `m5:int64` `read R8` THEN
    GHOST_INTRO_TAC `m6:int64` `read R9` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_ALT_EXEC false ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l2" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l2" false;
    ALL_TAC] THEN

  (*** Reduction step 6, folding in l1 ***)

  ENSURES_SEQUENCE_TAC `pc + 2085`
   `\s. read RSP s = stackpointer /\
        read RDI s = z /\
        read (memory :> bytes64 (stackpointer)) s = l0 /\
        (bignum_of_wordlist
          [read R9 s; read R10 s; read R11 s; read R12 s; read R13 s; read R14 s; read R15 s] ==
         bignum_of_wordlist[l1;l2;l3;l4;l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read R10` THEN
    GHOST_INTRO_TAC `m1:int64` `read R11` THEN
    GHOST_INTRO_TAC `m2:int64` `read R12` THEN
    GHOST_INTRO_TAC `m3:int64` `read R13` THEN
    GHOST_INTRO_TAC `m4:int64` `read R14` THEN
    GHOST_INTRO_TAC `m5:int64` `read R15` THEN
    GHOST_INTRO_TAC `m6:int64` `read R8` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_ALT_EXEC false ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l1" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l1" false;
    ALL_TAC] THEN

  (*** Reduction step 7, folding in l0 ***)

  ENSURES_SEQUENCE_TAC `pc + 2265`
   `\s. read RSP s = stackpointer /\
        read RDI s = z /\
        (bignum_of_wordlist
          [read R8 s; read R9 s; read R10 s; read R11 s; read R12 s; read R13 s; read R14 s] ==
         m * n + r) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read R9` THEN
    GHOST_INTRO_TAC `m1:int64` `read R10` THEN
    GHOST_INTRO_TAC `m2:int64` `read R11` THEN
    GHOST_INTRO_TAC `m3:int64` `read R12` THEN
    GHOST_INTRO_TAC `m4:int64` `read R13` THEN
    GHOST_INTRO_TAC `m5:int64` `read R14` THEN
    GHOST_INTRO_TAC `m6:int64` `read R15` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_ALT_EXEC false ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `m * n + r:num`)) THEN
    N448_CONG_STEP_TAC ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l0" false;
    ALL_TAC] THEN

  (*** The final reduction ***)

  GHOST_INTRO_TAC `d0:int64` `read R8` THEN
  GHOST_INTRO_TAC `d1:int64` `read R9` THEN
  GHOST_INTRO_TAC `d2:int64` `read R10` THEN
  GHOST_INTRO_TAC `d3:int64` `read R11` THEN
  GHOST_INTRO_TAC `d4:int64` `read R12` THEN
  GHOST_INTRO_TAC `d5:int64` `read R13` THEN
  GHOST_INTRO_TAC `d6:int64` `read R14` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o GEN_REWRITE_RULE I [CONG]) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  N448_FINAL_TAC BIGNUM_MADD_N448_ALT_EXEC 0 0);;

let BIGNUM_MADD_N448_ALT_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z x m y n c r pc stackpointer returnaddress.
      nonoverlapping (word_sub stackpointer (word 104),112) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 104),104))
          [(word pc,LENGTH bignum_madd_n448_alt_tmc); (x,8 * 7); (y,8 * 7); (c,8 * 7)] /\
      nonoverlapping (word pc,LENGTH bignum_madd_n448_alt_tmc) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) bignum_madd_n448_alt_tmc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                C_ARGUMENTS [z; x; y; c] s /\
                bignum_from_memory (x,7) s = m /\
                bignum_from_memory (y,7) s = n /\
                bignum_from_memory (c,7) s = r)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                bignum_from_memory (z,7) s = (m * n + r) MOD n_448)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 104),104)])`,
  X86_PROMOTE_RETURN_STACK_TAC bignum_madd_n448_alt_tmc BIGNUM_MADD_N448_ALT_CORRECT
    `[RBX; RBP; R12; R13; R14; R15]` 104);;

let BIGNUM_MADD_N448_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x m y n c r pc stackpointer returnaddress.
      nonoverlapping (word_sub stackpointer (word 104),112) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 104),104))
          [(word pc,LENGTH bignum_madd_n448_alt_mc); (x,8 * 7); (y,8 * 7); (c,8 * 7)] /\
      nonoverlapping (word pc,LENGTH bignum_madd_n448_alt_mc) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) bignum_madd_n448_alt_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                C_ARGUMENTS [z; x; y; c] s /\
                bignum_from_memory (x,7) s = m /\
                bignum_from_memory (y,7) s = n /\
                bignum_from_memory (c,7) s = r)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                bignum_from_memory (z,7) s = (m * n + r) MOD n_448)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 104),104)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MADD_N448_ALT_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_madd_n448_alt_windows_mc = define_from_elf
   "bignum_madd_n448_alt_windows_mc" "x86/curve448/bignum_madd_n448_alt.obj";;

let bignum_madd_n448_alt_windows_tmc = define_trimmed "bignum_madd_n448_alt_windows_tmc" bignum_madd_n448_alt_windows_mc;;

let BIGNUM_MADD_N448_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x m y n c r pc stackpointer returnaddress.
      nonoverlapping (word_sub stackpointer (word 120),128) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 120),120))
          [(word pc,LENGTH bignum_madd_n448_alt_windows_tmc); (x,8 * 7); (y,8 * 7); (c,8 * 7)] /\
      nonoverlapping (word pc,LENGTH bignum_madd_n448_alt_windows_tmc) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) bignum_madd_n448_alt_windows_tmc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                WINDOWS_C_ARGUMENTS [z; x; y; c] s /\
                bignum_from_memory (x,7) s = m /\
                bignum_from_memory (y,7) s = n /\
                bignum_from_memory (c,7) s = r)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                bignum_from_memory (z,7) s = (m * n + r) MOD n_448)
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 120),120)])`,
  WINDOWS_X86_WRAP_STACK_TAC
    bignum_madd_n448_alt_windows_tmc bignum_madd_n448_alt_tmc
    BIGNUM_MADD_N448_ALT_CORRECT
    `[RBX; RBP; R12; R13; R14; R15]` 104);;

let BIGNUM_MADD_N448_ALT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x m y n c r pc stackpointer returnaddress.
      nonoverlapping (word_sub stackpointer (word 120),128) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 120),120))
          [(word pc,LENGTH bignum_madd_n448_alt_windows_mc); (x,8 * 7); (y,8 * 7); (c,8 * 7)] /\
      nonoverlapping (word pc,LENGTH bignum_madd_n448_alt_windows_mc) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) bignum_madd_n448_alt_windows_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                WINDOWS_C_ARGUMENTS [z; x; y; c] s /\
                bignum_from_memory (x,7) s = m /\
                bignum_from_memory (y,7) s = n /\
                bignum_from_memory (c,7) s = r)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                bignum_from_memory (z,7) s = (m * n + r) MOD n_448)
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 120),120)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MADD_N448_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_madd_n448_alt" subroutine_signatures)
    BIGNUM_MADD_N448_ALT_CORRECT
    BIGNUM_MADD_N448_ALT_EXEC;;

let BIGNUM_MADD_N448_ALT_SAFE = time prove
 (`exists f_events.
       forall e z x y c pc stackpointer.
           ALL (nonoverlapping (stackpointer,56))
           [word pc,2534; z,8 * 7; x,8 * 7; y,8 * 7; c,8 * 7] /\
           nonoverlapping (z,8 * 7) (word pc,2534)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) (BUTLAST bignum_madd_n448_alt_tmc) /\
                    read RIP s = word (pc + 14) /\
                    read RSP s = stackpointer /\
                    C_ARGUMENTS [z; x; y; c] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 2519) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y c z pc stackpointer /\
                         memaccess_inbounds e2
                         [x,56; y,56; c,56; z,56; stackpointer,56]
                         [z,56; stackpointer,56]))
               (MAYCHANGE
                [RIP; RAX; RBX; RCX; RDX; RBP; RSI; R8; R9; R10; R11; R12;
                 R13; R14; R15] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE
                [memory :> bignum (z,7); memory :> bytes (stackpointer,56)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MADD_N448_ALT_EXEC);;

let BIGNUM_MADD_N448_ALT_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z x y c pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 104),112) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 104),104))
        [word pc,LENGTH bignum_madd_n448_alt_tmc; x,8 * 7; y,8 * 7; c,8 * 7] /\
        nonoverlapping (word pc,LENGTH bignum_madd_n448_alt_tmc) (z,8 * 7)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_madd_n448_alt_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; x; y; c] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events x y c z pc (word_sub stackpointer (word 104))
                        returnaddress /\
                      memaccess_inbounds e2
                        [x,56; y,56; c,56; z,56; word_sub stackpointer (word 104),56;
                         word_sub stackpointer (word 48),56]
                        [z,56; word_sub stackpointer (word 104),56;
                         word_sub stackpointer (word 48),48]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bignum (z,7);
              memory :> bytes (word_sub stackpointer (word 104),104)])`,
  X86_PROMOTE_RETURN_STACK_TAC bignum_madd_n448_alt_tmc BIGNUM_MADD_N448_ALT_SAFE
    `[RBX; RBP; R12; R13; R14; R15]` 104
  THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MADD_N448_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z x y c pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 104),112) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 104),104))
        [word pc,LENGTH bignum_madd_n448_alt_mc; x,8 * 7; y,8 * 7; c,8 * 7] /\
        nonoverlapping (word pc,LENGTH bignum_madd_n448_alt_mc) (z,8 * 7)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_madd_n448_alt_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; x; y; c] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events x y c z pc (word_sub stackpointer (word 104))
                        returnaddress /\
                      memaccess_inbounds e2
                        [x,56; y,56; c,56; z,56; word_sub stackpointer (word 104),56;
                         word_sub stackpointer (word 48),56]
                        [z,56; word_sub stackpointer (word 104),56;
                         word_sub stackpointer (word 48),48]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bignum (z,7);
              memory :> bytes (word_sub stackpointer (word 104),104)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MADD_N448_ALT_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MADD_N448_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z x y c pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 120),128) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 120),120))
        [word pc,LENGTH bignum_madd_n448_alt_windows_tmc; x,8 * 7; y,8 * 7; c,8 * 7] /\
        nonoverlapping (word pc,LENGTH bignum_madd_n448_alt_windows_tmc) (z,8 * 7)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_madd_n448_alt_windows_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [z; x; y; c] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events x y c z pc (word_sub stackpointer (word 120))
                        returnaddress /\
                      memaccess_inbounds e2
                        [x,56; y,56; c,56; z,56; word_sub stackpointer (word 120),56;
                         word_sub stackpointer (word 64),72]
                        [z,56; word_sub stackpointer (word 120),56;
                         word_sub stackpointer (word 64),64]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bignum (z,7);
              memory :> bytes (word_sub stackpointer (word 120),120)])`,
  WINDOWS_X86_WRAP_STACK_TAC
    bignum_madd_n448_alt_windows_tmc bignum_madd_n448_alt_tmc
    BIGNUM_MADD_N448_ALT_SAFE
    `[RBX; RBP; R12; R13; R14; R15]` 104
  THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MADD_N448_ALT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z x y c pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 120),128) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 120),120))
        [word pc,LENGTH bignum_madd_n448_alt_windows_mc; x,8 * 7; y,8 * 7; c,8 * 7] /\
        nonoverlapping (word pc,LENGTH bignum_madd_n448_alt_windows_mc) (z,8 * 7)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_madd_n448_alt_windows_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [z; x; y; c] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events x y c z pc (word_sub stackpointer (word 120))
                        returnaddress /\
                      memaccess_inbounds e2
                        [x,56; y,56; c,56; z,56; word_sub stackpointer (word 120),56;
                         word_sub stackpointer (word 64),72]
                        [z,56; word_sub stackpointer (word 120),56;
                         word_sub stackpointer (word 64),64]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bignum (z,7);
              memory :> bytes (word_sub stackpointer (word 120),120)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MADD_N448_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
