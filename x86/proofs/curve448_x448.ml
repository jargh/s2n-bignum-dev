(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The x448 function for curve448.                                           *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/bignum_inv_p448.ml";;

needs "EC/x448.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(**** print_literal_from_elf "x86/curve448/curve448_x448.o";;
 ****)

let curve448_x448_mc = define_assert_from_elf
  "curve448_x448_mc" "x86/curve448/curve448_x448.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0x80; 0x02; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 640)) *)
  0x48; 0x89; 0xbc; 0x24; 0x68; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,616))) (% rdi) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x4c; 0x8b; 0x02;        (* MOV (% r8) (Memop Quadword (%% (rdx,0))) *)
  0x4c; 0x8b; 0x4a; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x8b; 0x52; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x8b; 0x5a; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x8b; 0x62; 0x20;  (* MOV (% r12) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x8b; 0x6a; 0x28;  (* MOV (% r13) (Memop Quadword (%% (rdx,40))) *)
  0x4c; 0x8b; 0x72; 0x30;  (* MOV (% r14) (Memop Quadword (%% (rdx,48))) *)
  0x4c; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r14) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x48; 0x89; 0x84; 0x24; 0x78; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,632))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,448))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,456))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,464))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,472))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,480))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,488))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,496))) (% r14) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,448))) *)
  0x4c; 0x2b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,456))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,464))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,472))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,480))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,488))) *)
  0x4c; 0x1b; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,496))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,560))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,568))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,576))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,584))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,592))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,600))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,608))) (% r14) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,448))) *)
  0x4c; 0x03; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,456))) *)
  0x4c; 0x13; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,464))) *)
  0x4c; 0x13; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,472))) *)
  0x4c; 0x13; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,480))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,488))) *)
  0x4c; 0x13; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,496))) *)
  0x4c; 0x13; 0xb4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,504))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,512))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,520))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,528))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,536))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,544))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,552))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,560)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,560)) *)
  0xe8; 0xbe; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13758)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0xe8; 0xa9; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13737)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x2b; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,560))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,568))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,576))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,584))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,592))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x1b; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,600))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,608))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,352))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,360))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,368))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,376))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% r14) *)
  0xba; 0xaa; 0x98; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 39082)) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x8c; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsp,336))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x94; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsp,344))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsp,352))) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xa4; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsp,360))) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xac; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsp,368))) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xb4; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MULX4 (% r14,% rax) (% rdx,Memop Quadword (%% (rsp,376))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MULX4 (% r15,% rax) (% rdx,Memop Quadword (%% (rsp,384))) *)
  0x49; 0x11; 0xc6;        (* ADC (% r14) (% rax) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,560))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,568))) *)
  0x4c; 0x13; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,576))) *)
  0x4c; 0x13; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,584))) *)
  0x4c; 0x13; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,592))) *)
  0x4c; 0x13; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,600))) *)
  0x4c; 0x13; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,608))) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xf8;        (* MOV (% rax) (% r15) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4d; 0x01; 0xf8;        (* ADD (% r8) (% r15) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,560)) *)
  0xe8; 0xfd; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 12029)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,392)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0xe0; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 12000)) *)
  0xb8; 0xbe; 0x01; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 446)) *)
  0x48; 0x89; 0x84; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,624))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,448))) *)
  0x4c; 0x2b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,456))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,464))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,472))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,480))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,488))) *)
  0x4c; 0x1b; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,496))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r14) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x03; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,392))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,400))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x13; 0x94; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,408))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x13; 0x9c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,416))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,424))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x13; 0xac; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,432))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x13; 0xb4; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,440))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (% r14) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x2b; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,392))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,400))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,408))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,416))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,424))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x1b; 0xac; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,432))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,440))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r14) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,448))) *)
  0x4c; 0x03; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,456))) *)
  0x4c; 0x13; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,464))) *)
  0x4c; 0x13; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,472))) *)
  0x4c; 0x13; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,480))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,488))) *)
  0x4c; 0x13; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,496))) *)
  0x4c; 0x13; 0xb4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% r14) *)
  0x48; 0x8b; 0x94; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,624))) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0xc1; 0xea; 0x06;  (* SHR (% rdx) (Imm8 (word 6)) *)
  0x48; 0x8b; 0x14; 0xd4;  (* MOV (% rdx) (Memop Quadword (%%% (rsp,3,rdx))) *)
  0x48; 0xd3; 0xea;        (* SHR (% rdx) (% cl) *)
  0x48; 0x83; 0xe2; 0x01;  (* AND (% rdx) (Imm8 (word 1)) *)
  0x48; 0x3b; 0x94; 0x24; 0x78; 0x02; 0x00; 0x00;
                           (* CMP (% rdx) (Memop Quadword (%% (rsp,632))) *)
  0x48; 0x89; 0x94; 0x24; 0x78; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,632))) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,560))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x89; 0x84; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,568))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x89; 0x84; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,576))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,304))) *)
  0x48; 0x89; 0x84; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,584))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,312))) *)
  0x48; 0x89; 0x84; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,592))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,320))) *)
  0x48; 0x89; 0x84; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,600))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,328))) *)
  0x48; 0x89; 0x84; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,608))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x89; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,504))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x89; 0x84; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,512))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x89; 0x84; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,520))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0x89; 0x84; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,528))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x89; 0x84; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,536))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x89; 0x84; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,544))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x89; 0x84; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,552))) (% rax) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,448)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0x9a; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10650)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,336)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,224)) *)
  0x48; 0x8d; 0x54; 0x24; 0x70;
                           (* LEA (% rdx) (%% (rsp,112)) *)
  0xe8; 0x80; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10624)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,560)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,560)) *)
  0xe8; 0xfd; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11773)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,336))) *)
  0x4c; 0x2b; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,448))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,344))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,456))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,352))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,464))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,360))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,472))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,368))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,480))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,376))) *)
  0x4c; 0x1b; 0xac; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,488))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,384))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,496))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% r14) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,336))) *)
  0x4c; 0x03; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,448))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,344))) *)
  0x4c; 0x13; 0x8c; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,456))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,352))) *)
  0x4c; 0x13; 0x94; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,464))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,360))) *)
  0x4c; 0x13; 0x9c; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,472))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,368))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,480))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,376))) *)
  0x4c; 0x13; 0xac; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,488))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,384))) *)
  0x4c; 0x13; 0xb4; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,496))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,448))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,456))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,464))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,472))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,480))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,488))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,496))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0xe8; 0x18; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11288)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0xe8; 0x03; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11267)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x2b; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,560))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,568))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,576))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,584))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,592))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x1b; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,600))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,608))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,352))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,360))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,368))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,376))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,448)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,448)) *)
  0xe8; 0x06; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11014)) *)
  0xba; 0xaa; 0x98; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 39082)) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x8c; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsp,336))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x94; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsp,344))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsp,352))) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xa4; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsp,360))) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xac; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsp,368))) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xb4; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MULX4 (% r14,% rax) (% rdx,Memop Quadword (%% (rsp,376))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MULX4 (% r15,% rax) (% rdx,Memop Quadword (%% (rsp,384))) *)
  0x49; 0x11; 0xc6;        (* ADC (% r14) (% rax) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,560))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,568))) *)
  0x4c; 0x13; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,576))) *)
  0x4c; 0x13; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,584))) *)
  0x4c; 0x13; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,592))) *)
  0x4c; 0x13; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,600))) *)
  0x4c; 0x13; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,608))) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xf8;        (* MOV (% rax) (% r15) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4d; 0x01; 0xf8;        (* ADD (% r8) (% r15) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,560)) *)
  0xe8; 0x42; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9538)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,392)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0x25; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9509)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x54; 0x24; 0x38;
                           (* LEA (% rdx) (%% (rsp,56)) *)
  0xe8; 0x0b; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9483)) *)
  0x48; 0x8b; 0x84; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,624))) *)
  0x48; 0x83; 0xe8; 0x01;  (* SUB (% rax) (Imm8 (word 1)) *)
  0x48; 0x89; 0x84; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,624))) (% rax) *)
  0x48; 0x83; 0xf8; 0x02;  (* CMP (% rax) (Imm8 (word 2)) *)
  0x0f; 0x83; 0x1a; 0xf6; 0xff; 0xff;
                           (* JAE (Imm32 (word 4294964762)) *)
  0x48; 0x8b; 0x94; 0x24; 0x78; 0x02; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,632))) *)
  0x48; 0x85; 0xd2;        (* TEST (% rdx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,448))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,504))) *)
  0x48; 0x89; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,504))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,456))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,512))) *)
  0x48; 0x89; 0x84; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,512))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,464))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,520))) *)
  0x48; 0x89; 0x84; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,520))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,472))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,528))) *)
  0x48; 0x89; 0x84; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,528))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,480))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,536))) *)
  0x48; 0x89; 0x84; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,536))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,488))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,544))) *)
  0x48; 0x89; 0x84; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,544))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,496))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,552))) *)
  0x48; 0x89; 0x84; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,552))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,392))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,400))) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,400))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x48; 0x89; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,408))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,416))) *)
  0x48; 0x89; 0x84; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,416))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,424))) *)
  0x48; 0x89; 0x84; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,424))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,432))) *)
  0x48; 0x89; 0x84; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,432))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x0f; 0x44; 0x84; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsp,440))) *)
  0x48; 0x89; 0x84; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,440))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x2b; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,392))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,400))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,408))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,416))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,424))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x1b; 0xac; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,432))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,440))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,560))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,568))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,576))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,584))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,592))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,600))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,608))) (% r14) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x03; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,392))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,400))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x13; 0x94; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,408))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x13; 0x9c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,416))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,424))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x13; 0xac; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,432))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x13; 0xb4; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,440))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,504))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,512))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,520))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,528))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,536))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,544))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,552))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,560)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,560)) *)
  0xe8; 0x31; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9777)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0xe8; 0x1c; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9756)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x2b; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,560))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,568))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,576))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,584))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,592))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x1b; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,600))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,608))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,352))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,360))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,368))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,376))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% r14) *)
  0xba; 0xaa; 0x98; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 39082)) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x8c; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsp,336))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x94; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsp,344))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsp,352))) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xa4; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsp,360))) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xac; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsp,368))) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xb4; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MULX4 (% r14,% rax) (% rdx,Memop Quadword (%% (rsp,376))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MULX4 (% r15,% rax) (% rdx,Memop Quadword (%% (rsp,384))) *)
  0x49; 0x11; 0xc6;        (* ADC (% r14) (% rax) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,560))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,568))) *)
  0x4c; 0x13; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,576))) *)
  0x4c; 0x13; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,584))) *)
  0x4c; 0x13; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,592))) *)
  0x4c; 0x13; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,600))) *)
  0x4c; 0x13; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,608))) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xf8;        (* MOV (% rax) (% r15) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4d; 0x01; 0xf8;        (* ADD (% r8) (% r15) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,560)) *)
  0xe8; 0x70; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8048)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,392)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0x53; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8019)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x2b; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,392))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,400))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,408))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,416))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,424))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x1b; 0xac; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,432))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,440))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,560))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,568))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,576))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,584))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,592))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,600))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,608))) (% r14) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x03; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,392))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,400))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x13; 0x94; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,408))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x13; 0x9c; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,416))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x13; 0xa4; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,424))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x13; 0xac; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,432))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x13; 0xb4; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,440))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,504))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,512))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,520))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,528))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,536))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,544))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,552))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,560)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,560)) *)
  0xe8; 0x00; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8704)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0xe8; 0xeb; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8683)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x4c; 0x2b; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,560))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,568))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,576))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,584))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,592))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x4c; 0x1b; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,600))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x4c; 0x1b; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,608))) *)
  0x48; 0x0f; 0x42; 0xc3;  (* CMOVB (% rax) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xcb;        (* SBB (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,352))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,360))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,368))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,376))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% r14) *)
  0xba; 0xaa; 0x98; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 39082)) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x8c; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsp,336))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x94; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsp,344))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsp,352))) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xa4; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsp,360))) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xac; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsp,368))) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xb4; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MULX4 (% r14,% rax) (% rdx,Memop Quadword (%% (rsp,376))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MULX4 (% r15,% rax) (% rdx,Memop Quadword (%% (rsp,384))) *)
  0x49; 0x11; 0xc6;        (* ADC (% r14) (% rax) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,560))) *)
  0x4c; 0x13; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,568))) *)
  0x4c; 0x13; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,576))) *)
  0x4c; 0x13; 0x9c; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,584))) *)
  0x4c; 0x13; 0xa4; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,592))) *)
  0x4c; 0x13; 0xac; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,600))) *)
  0x4c; 0x13; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,608))) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xf8;        (* MOV (% rax) (% r15) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967296)) *)
  0x4d; 0x01; 0xf8;        (* ADD (% r8) (% r15) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xcb;  (* CMOVB (% rcx) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,560)) *)
  0xe8; 0x3f; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6975)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,392)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0x22; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6946)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,392)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,392)) *)
  0x48; 0x89; 0xbc; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% rdi) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8d; 0x45; 0xff;  (* LEA (% rax) (%% (rbp,18446744073709551615)) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0xbb; 0xff; 0xff; 0xff; 0xff; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rbx) (Imm64 (word 18446744069414584319)) *)
  0x48; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rbx) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x89; 0x6c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rbp) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x49; 0x19; 0xc1;        (* SBB (% r9) (% rax) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x49; 0x19; 0xc2;        (* SBB (% r10) (% rax) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x49; 0x19; 0xdb;        (* SBB (% r11) (% rbx) *)
  0x4c; 0x8b; 0x66; 0x20;  (* MOV (% r12) (Memop Quadword (%% (rsi,32))) *)
  0x49; 0x19; 0xc4;        (* SBB (% r12) (% rax) *)
  0x4c; 0x8b; 0x6e; 0x28;  (* MOV (% r13) (Memop Quadword (%% (rsi,40))) *)
  0x49; 0x19; 0xc5;        (* SBB (% r13) (% rax) *)
  0x4c; 0x8b; 0x76; 0x30;  (* MOV (% r14) (Memop Quadword (%% (rsi,48))) *)
  0x49; 0x19; 0xc6;        (* SBB (% r14) (% rax) *)
  0x4c; 0x0f; 0x42; 0x06;  (* CMOVB (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x0f; 0x42; 0x4e; 0x08;
                           (* CMOVB (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x0f; 0x42; 0x56; 0x10;
                           (* CMOVB (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x0f; 0x42; 0x5e; 0x18;
                           (* CMOVB (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x0f; 0x42; 0x66; 0x20;
                           (* CMOVB (% r12) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x0f; 0x42; 0x6e; 0x28;
                           (* CMOVB (% r13) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x0f; 0x42; 0x76; 0x30;
                           (* CMOVB (% r14) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r14) *)
  0x48; 0x89; 0x6c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rbp) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% rax) *)
  0xb9; 0x00; 0x00; 0x00; 0x04;
                           (* MOV (% ecx) (Imm32 (word 67108864)) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rax) *)
  0x48; 0x89; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rcx) *)
  0x48; 0x89; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rax) *)
  0x48; 0xc7; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00; 0x12; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (Imm32 (word 18)) *)
  0x48; 0xc7; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (Imm32 (word 1)) *)
  0xe9; 0xc5; 0x07; 0x00; 0x00;
                           (* JMP (Imm32 (word 1989)) *)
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
  0x48; 0x89; 0xbc; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% rdi) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x4c; 0x21; 0xe8;        (* AND (% rax) (% r13) *)
  0x4c; 0x89; 0xf6;        (* MOV (% rsi) (% r14) *)
  0x4c; 0x21; 0xfe;        (* AND (% rsi) (% r15) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x89; 0xb4; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% rsi) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xee; 0x3b;
                           (* SHRD (% rsi) (% rbp) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rsi) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xfd; 0x3b;
                           (* SHRD (% rbp) (% rdi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x6c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x0f; 0xac; 0xf1; 0x3b;
                           (* SHRD (% rcx) (% rsi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x4c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rcx) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xdf; 0x3b;
                           (* SHRD (% rdi) (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x7c; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rdi) *)
  0x31; 0xff;              (* XOR (% edi) (% edi) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xee; 0x3b;
                           (* SHRD (% rsi) (% rbp) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rsi) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xcb; 0x3b;
                           (* SHRD (% rbx) (% rcx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x5c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rbx) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xfd; 0x3b;
                           (* SHRD (% rbp) (% rdi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x6c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x0f; 0xac; 0xf1; 0x3b;
                           (* SHRD (% rcx) (% rsi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x4c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rcx) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x48; 0x8b; 0x4c; 0x24; 0x38;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x31; 0xc9;        (* XOR (% rcx) (% r9) *)
  0x4c; 0x21; 0xc1;        (* AND (% rcx) (% r8) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x48; 0x8b; 0x54; 0x24; 0x78;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x31; 0xda;        (* XOR (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x29; 0xd1;        (* SUB (% rcx) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xdf; 0x3b;
                           (* SHRD (% rdi) (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x7c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rdi) *)
  0x48; 0x0f; 0xac; 0xcb; 0x3b;
                           (* SHRD (% rbx) (% rcx) (Imm8 (word 59)) *)
  0x48; 0xc1; 0xf9; 0x3b;  (* SAR (% rcx) (Imm8 (word 59)) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x89; 0x5c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rbx) *)
  0x48; 0x8b; 0x5c; 0x24; 0x38;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x89; 0x4c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rcx) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x4c; 0x31; 0xeb;        (* XOR (% rbx) (% r13) *)
  0x4c; 0x21; 0xe3;        (* AND (% rbx) (% r12) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x48; 0x8b; 0x54; 0x24; 0x78;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x31; 0xfa;        (* XOR (% rdx) (% r15) *)
  0x4c; 0x21; 0xf2;        (* AND (% rdx) (% r14) *)
  0x48; 0x29; 0xd3;        (* SUB (% rbx) (% rdx) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xee; 0x3b;
                           (* SHRD (% rsi) (% rbp) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rsi) *)
  0x48; 0x0f; 0xac; 0xdd; 0x3b;
                           (* SHRD (% rbp) (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x6c; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rbp) *)
  0x48; 0xc1; 0xfb; 0x3b;  (* SAR (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x5c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x8b; 0xac; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,264))) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x9c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0xac; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rbp) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rcx) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x89; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rsi) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x9c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rbp) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rcx) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x89; 0xb4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rsi) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0xac; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% rbp) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rcx) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x89; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% rsi) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x4c; 0x89; 0xc9;        (* MOV (% rcx) (% r9) *)
  0x4c; 0x21; 0xc1;        (* AND (% rcx) (% r8) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x29; 0xd1;        (* SUB (% rcx) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xca;        (* ADC (% rdx) (% rcx) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x89; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% rbx) *)
  0x48; 0x89; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% rdx) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x4c; 0x89; 0xeb;        (* MOV (% rbx) (% r13) *)
  0x4c; 0x21; 0xe3;        (* AND (% rbx) (% r12) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x4c; 0x89; 0xfa;        (* MOV (% rdx) (% r15) *)
  0x4c; 0x21; 0xf2;        (* AND (% rdx) (% r14) *)
  0x48; 0x29; 0xd3;        (* SUB (% rbx) (% rdx) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rbp) *)
  0x48; 0x89; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% rdx) *)
  0x4c; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x89; 0xf1;        (* MOV (% rcx) (% r14) *)
  0x48; 0xc1; 0xf9; 0x3f;  (* SAR (% rcx) (Imm8 (word 63)) *)
  0x48; 0x8b; 0x9c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x89; 0xd8;        (* MOV (% rax) (% rbx) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x89; 0xda;        (* MOV (% rdx) (% rbx) *)
  0x48; 0xc1; 0xea; 0x20;  (* SHR (% rdx) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc2;        (* SUB (% r10) (% rax) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xde;        (* ADD (% r14) (% rbx) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xca;        (* MOV (% rdx) (% rcx) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x48; 0x89; 0xc8;        (* MOV (% rax) (% rcx) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x01; 0xd0;        (* ADD (% rax) (% rdx) *)
  0x49; 0x01; 0xc8;        (* ADD (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r9) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x4c; 0x89; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r10) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x4c; 0x89; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r11) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x4c; 0x89; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r12) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4c; 0x89; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r13) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x4c; 0x89; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r14) *)
  0x4c; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,240))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,248))) *)
  0x4c; 0x89; 0xf1;        (* MOV (% rcx) (% r14) *)
  0x48; 0xc1; 0xf9; 0x3f;  (* SAR (% rcx) (Imm8 (word 63)) *)
  0x48; 0x8b; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x89; 0xd8;        (* MOV (% rax) (% rbx) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x89; 0xda;        (* MOV (% rdx) (% rbx) *)
  0x48; 0xc1; 0xea; 0x20;  (* SHR (% rdx) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc2;        (* SUB (% r10) (% rax) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xde;        (* ADD (% r14) (% rbx) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xca;        (* MOV (% rdx) (% rcx) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x48; 0x89; 0xc8;        (* MOV (% rax) (% rcx) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x01; 0xd0;        (* ADD (% rax) (% rdx) *)
  0x49; 0x01; 0xc8;        (* ADD (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% r9) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x4c; 0x89; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% r10) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x4c; 0x89; 0x9c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% r11) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x4c; 0x89; 0xa4; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% r12) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4c; 0x89; 0xac; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% r13) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x4c; 0x89; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% r14) *)
  0x48; 0x8b; 0xb4; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,280))) *)
  0x4c; 0x8b; 0x24; 0x24;  (* MOV (% r12) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x40;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,64))) *)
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
  0x48; 0x89; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% rbp) *)
  0x4c; 0x89; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r9) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,304))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,312))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,304))) *)
  0x49; 0x0f; 0xaf; 0xd2;  (* IMUL (% rdx) (% r10) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,296))) *)
  0x4c; 0x0f; 0xaf; 0x94; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* IMUL (% r10) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x01; 0xd5;        (* ADD (% rbp) (% r10) *)
  0x48; 0x89; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rcx) *)
  0x48; 0x89; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% rbp) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,304))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,312))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,304))) *)
  0x49; 0x0f; 0xaf; 0xd1;  (* IMUL (% rdx) (% r9) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,296))) *)
  0x4c; 0x0f; 0xaf; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* IMUL (% r9) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x48; 0x89; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rcx) *)
  0x48; 0x89; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% rbp) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,304))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,312))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,304))) *)
  0x49; 0x0f; 0xaf; 0xd1;  (* IMUL (% rdx) (% r9) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,296))) *)
  0x4c; 0x0f; 0xaf; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* IMUL (% r9) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x4b; 0x8d; 0x74; 0x1b; 0x01;
                           (* LEA (% rsi) (%%%% (r11,0,r11,&1)) *)
  0x49; 0x89; 0xc8;        (* MOV (% r8) (% rcx) *)
  0x49; 0x89; 0xc2;        (* MOV (% r10) (% rax) *)
  0x49; 0x89; 0xdc;        (* MOV (% r12) (% rbx) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x48; 0x89; 0xb4; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% rsi) *)
  0x48; 0xff; 0x8c; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* DEC (Memop Quadword (%% (rsp,272))) *)
  0x0f; 0x85; 0x7f; 0xea; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294961791)) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x40;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,64))) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4c; 0x89; 0xa4; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r12) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x4c; 0x89; 0xac; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r13) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x89; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r14) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x4c; 0x89; 0xbc; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r15) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x89; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r14) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x4c; 0x89; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r15) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x4d; 0x21; 0xc1;        (* AND (% r9) (% r8) *)
  0x49; 0xf7; 0xd9;        (* NEG (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x49; 0x29; 0xd1;        (* SUB (% r9) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x89; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r14) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r9) *)
  0x4c; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x89; 0xf1;        (* MOV (% rcx) (% r14) *)
  0x48; 0xc1; 0xf9; 0x3f;  (* SAR (% rcx) (Imm8 (word 63)) *)
  0x48; 0x8b; 0x9c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x89; 0xd8;        (* MOV (% rax) (% rbx) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x89; 0xda;        (* MOV (% rdx) (% rbx) *)
  0x48; 0xc1; 0xea; 0x20;  (* SHR (% rdx) (Imm8 (word 32)) *)
  0x49; 0x29; 0xc2;        (* SUB (% r10) (% rax) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xde;        (* ADD (% r14) (% rbx) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xca;        (* MOV (% rdx) (% rcx) *)
  0x48; 0xc1; 0xfa; 0x3f;  (* SAR (% rdx) (Imm8 (word 63)) *)
  0x48; 0x89; 0xc8;        (* MOV (% rax) (% rcx) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x48; 0x01; 0xd0;        (* ADD (% rax) (% rdx) *)
  0x49; 0x01; 0xc8;        (* ADD (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r9) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x4c; 0x89; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r10) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x4c; 0x89; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r11) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x4c; 0x89; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r12) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4c; 0x89; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r13) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x4c; 0x89; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r14) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8d; 0x45; 0xff;  (* LEA (% rax) (%% (rbp,18446744073709551615)) *)
  0x48; 0xbb; 0xff; 0xff; 0xff; 0xff; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rbx) (Imm64 (word 18446744069414584319)) *)
  0x4c; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x49; 0x19; 0xc1;        (* SBB (% r9) (% rax) *)
  0x4c; 0x8b; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x49; 0x19; 0xc2;        (* SBB (% r10) (% rax) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x49; 0x19; 0xdb;        (* SBB (% r11) (% rbx) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x49; 0x19; 0xc4;        (* SBB (% r12) (% rax) *)
  0x4c; 0x8b; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,168))) *)
  0x49; 0x19; 0xc5;        (* SBB (% r13) (% rax) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,176))) *)
  0x49; 0x19; 0xc6;        (* SBB (% r14) (% rax) *)
  0x4c; 0x0f; 0x42; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* CMOVB (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x0f; 0x42; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* CMOVB (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x0f; 0x42; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* CMOVB (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x0f; 0x42; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* CMOVB (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x0f; 0x42; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* CMOVB (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x0f; 0x42; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* CMOVB (% r13) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x0f; 0x42; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* CMOVB (% r14) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,320))) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x4c; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r14) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,392)) *)
  0xe8; 0xb8; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 184)) *)
  0x48; 0xba; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967296)) *)
  0x4c; 0x8b; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,504))) *)
  0x49; 0x83; 0xc0; 0x01;  (* ADD (% r8) (Imm8 (word 1)) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,512))) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x4c; 0x8b; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,520))) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,528))) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,536))) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x4c; 0x8b; 0xac; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,544))) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,552))) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0xf5;                    (* CMC *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0xbc; 0x24; 0x68; 0x02; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,616))) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x4c; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r14) *)
  0x48; 0x81; 0xc4; 0x80; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 640)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x48; 0x83; 0xec; 0x40;  (* SUB (% rsp) (Imm8 (word 64)) *)
  0x48; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdi) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x49; 0x01; 0xd9;        (* ADD (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% r13,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x49; 0x11; 0xdc;        (* ADC (% r12) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x76; 0x28;
                           (* MULX4 (% r14,% rbx) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x49; 0x11; 0xdd;        (* ADC (% r13) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x7e; 0x30;
                           (* MULX4 (% r15,% rbx) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x49; 0x11; 0xde;        (* ADC (% r14) (% rbx) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x46; 0x30;
                           (* MULX4 (% r8,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADOX (% r8) (% rbp) *)
  0x49; 0x11; 0xe8;        (* ADC (% r8) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x30;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x30;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x49; 0x11; 0xea;        (* ADC (% r10) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x51; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rcx,32))) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0x49; 0x11; 0xeb;        (* ADC (% r11) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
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
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x30;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x51; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rcx,48))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x4c; 0x89; 0x74; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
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
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x30;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x49; 0x11; 0xed;        (* ADC (% r13) (% rbp) *)
  0x4d; 0x89; 0xd6;        (* MOV (% r14) (% r10) *)
  0x4d; 0x0f; 0xac; 0xde; 0x20;
                           (* SHRD (% r14) (% r11) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xac; 0xe0; 0x20;
                           (* SHRD (% rax) (% r12) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe3;        (* MOV (% rbx) (% r12) *)
  0x4c; 0x0f; 0xac; 0xeb; 0x20;
                           (* SHRD (% rbx) (% r13) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0x4c; 0x0f; 0xac; 0xf9; 0x20;
                           (* SHRD (% rcx) (% r15) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xfa;        (* MOV (% rdx) (% r15) *)
  0x4c; 0x0f; 0xac; 0xc2; 0x20;
                           (* SHRD (% rdx) (% r8) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xc6;        (* MOV (% rsi) (% r8) *)
  0x4c; 0x0f; 0xac; 0xce; 0x20;
                           (* SHRD (% rsi) (% r9) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xcf;        (* MOV (% rdi) (% r9) *)
  0x4c; 0x0f; 0xac; 0xd7; 0x20;
                           (* SHRD (% rdi) (% r10) (Imm8 (word 32)) *)
  0x48; 0xbd; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x21; 0xd5;        (* AND (% rbp) (% r10) *)
  0x49; 0x01; 0xea;        (* ADD (% r10) (% rbp) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x4d; 0x11; 0xe4;        (* ADC (% r12) (% r12) *)
  0x4d; 0x11; 0xed;        (* ADC (% r13) (% r13) *)
  0x48; 0x11; 0xed;        (* ADC (% rbp) (% rbp) *)
  0x4c; 0x03; 0x3c; 0x24;  (* ADD (% r15) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x13; 0x44; 0x24; 0x08;
                           (* ADC (% r8) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x10;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x13; 0x54; 0x24; 0x18;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x13; 0x5c; 0x24; 0x20;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x13; 0x64; 0x24; 0x28;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x30;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xf7;        (* ADD (% r15) (% r14) *)
  0x49; 0x11; 0xc0;        (* ADC (% r8) (% rax) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0x49; 0x11; 0xca;        (* ADC (% r10) (% rcx) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x11; 0xf4;        (* ADC (% r12) (% rsi) *)
  0x49; 0x11; 0xfd;        (* ADC (% r13) (% rdi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xe8;        (* MOV (% rax) (% rbp) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm64 (word 4294967296)) *)
  0x49; 0x01; 0xef;        (* ADD (% r15) (% rbp) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0x48; 0x8b; 0x7c; 0x24; 0x38;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x89; 0x3f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r15) *)
  0x4c; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r9) *)
  0x4c; 0x89; 0x57; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r11) *)
  0x4c; 0x89; 0x67; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r13) *)
  0x48; 0x83; 0xc4; 0x40;  (* ADD (% rsp) (Imm8 (word 64)) *)
  0xc3;                    (* RET *)
  0x48; 0x83; 0xec; 0x40;  (* SUB (% rsp) (Imm8 (word 64)) *)
  0x48; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdi) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xb3; 0xf6; 0x46; 0x08;
                           (* MULX4 (% rax,% r9) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xab; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% r10) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xc4; 0xe2; 0xa3; 0xf6; 0x46; 0x18;
                           (* MULX4 (% rax,% r11) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% rbx) *)
  0xc4; 0xe2; 0x9b; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% r12) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xc4; 0xe2; 0x93; 0xf6; 0x46; 0x28;
                           (* MULX4 (% rax,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADCX (% r13) (% rbx) *)
  0xc4; 0xe2; 0x8b; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% r14) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0x83; 0xf6; 0x46; 0x20;
                           (* MULX4 (% r8,% r15) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADCX (% r15) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADCX (% r8) (% rbp) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x20;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADCX (% r10) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x4c; 0x89; 0x74; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0x48; 0x8b; 0x56; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADCX (% r12) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rax) (% rdx,% rdx) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% rax) (% rcx) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc2;
                           (* ADOX (% rax) (% rdx) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% rax) (% rcx) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc2;
                           (* ADOX (% rax) (% rdx) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% rax) (% rcx) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc2;
                           (* ADOX (% rax) (% rdx) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% r15) (% r15) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% r8) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc2;
                           (* ADOX (% r8) (% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADOX (% r10) (% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd9;
                           (* ADOX (% r11) (% rcx) *)
  0x48; 0x8b; 0x56; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0xc4; 0x62; 0xeb; 0xf6; 0xea;
                           (* MULX4 (% r13,% rdx) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe2;
                           (* ADOX (% r12) (% rdx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x4d; 0x89; 0xd6;        (* MOV (% r14) (% r10) *)
  0x4d; 0x0f; 0xac; 0xde; 0x20;
                           (* SHRD (% r14) (% r11) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x4c; 0x0f; 0xac; 0xe0; 0x20;
                           (* SHRD (% rax) (% r12) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe3;        (* MOV (% rbx) (% r12) *)
  0x4c; 0x0f; 0xac; 0xeb; 0x20;
                           (* SHRD (% rbx) (% r13) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0x4c; 0x0f; 0xac; 0xf9; 0x20;
                           (* SHRD (% rcx) (% r15) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xfa;        (* MOV (% rdx) (% r15) *)
  0x4c; 0x0f; 0xac; 0xc2; 0x20;
                           (* SHRD (% rdx) (% r8) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xc6;        (* MOV (% rsi) (% r8) *)
  0x4c; 0x0f; 0xac; 0xce; 0x20;
                           (* SHRD (% rsi) (% r9) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xcf;        (* MOV (% rdi) (% r9) *)
  0x4c; 0x0f; 0xac; 0xd7; 0x20;
                           (* SHRD (% rdi) (% r10) (Imm8 (word 32)) *)
  0x48; 0xbd; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x21; 0xd5;        (* AND (% rbp) (% r10) *)
  0x49; 0x01; 0xea;        (* ADD (% r10) (% rbp) *)
  0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 0)) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x4d; 0x11; 0xe4;        (* ADC (% r12) (% r12) *)
  0x4d; 0x11; 0xed;        (* ADC (% r13) (% r13) *)
  0x48; 0x11; 0xed;        (* ADC (% rbp) (% rbp) *)
  0x4c; 0x03; 0x3c; 0x24;  (* ADD (% r15) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x13; 0x44; 0x24; 0x08;
                           (* ADC (% r8) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x10;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x13; 0x54; 0x24; 0x18;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x13; 0x5c; 0x24; 0x20;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x13; 0x64; 0x24; 0x28;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x30;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xf7;        (* ADD (% r15) (% r14) *)
  0x49; 0x11; 0xc0;        (* ADC (% r8) (% rax) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0x49; 0x11; 0xca;        (* ADC (% r10) (% rcx) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x11; 0xf4;        (* ADC (% r12) (% rsi) *)
  0x49; 0x11; 0xfd;        (* ADC (% r13) (% rdi) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x89; 0xe8;        (* MOV (% rax) (% rbp) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm64 (word 4294967296)) *)
  0x49; 0x01; 0xef;        (* ADD (% r15) (% rbp) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0x48; 0x8b; 0x7c; 0x24; 0x38;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x89; 0x3f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r15) *)
  0x4c; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r9) *)
  0x4c; 0x89; 0x57; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r11) *)
  0x4c; 0x89; 0x67; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r13) *)
  0x48; 0x83; 0xc4; 0x40;  (* ADD (% rsp) (Imm8 (word 64)) *)
  0xc3                     (* RET *)
];;

let curve448_x448_tmc = define_trimmed "curve448_x448_tmc" curve448_x448_mc;;

let CURVE448_X448_EXEC = X86_MK_EXEC_RULE curve448_x448_tmc;;

(* ------------------------------------------------------------------------- *)
(* Common lemmas for the weakly reduced field operations. The first two are  *)
(* the same as in the proofs of bignum_mul_p448 and bignum_sqr_p448.         *)
(* ------------------------------------------------------------------------- *)

let VAL_WORD_AND_HIMASK_32 = prove
 (`!x:int64. val(word_and (word 18446744069414584320) x) =
             2 EXP 32 * val x DIV 2 EXP 32`,
  GEN_TAC THEN
  SUBGOAL_THEN `word_and (word 18446744069414584320) (x:int64) =
                word_shl (word_ushr x 32) 32`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN
  ARITH_TAC);;

(*** With theta = 2^224, 2^448 == theta + 1 (mod p_448), so writing the
 *** high half H = C + theta * D we have 2^448 * H == H + theta * D + rot(H)
 *** where rot(H) = D + theta * C is formed by the word_subword terms.
 ***)

let P448_FOLD_LEMMA = prove
 (`!h0 h1 h2 h3 h4 h5 h6:int64 l.
     (2 EXP 448 * bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] + l) MOD p_448 =
     (l + bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] +
      2 EXP 192 * val(word_and (word 18446744069414584320) h3) +
      2 EXP 256 * bignum_of_wordlist[h4;h5;h6] +
      bignum_of_wordlist
       [word_subword (word_join h4 h3:int128) (32,64);
        word_subword (word_join h5 h4:int128) (32,64);
        word_subword (word_join h6 h5:int128) (32,64);
        word_subword (word_join h0 h6:int128) (32,64);
        word_subword (word_join h1 h0:int128) (32,64);
        word_subword (word_join h2 h1:int128) (32,64);
        word_subword (word_join h3 h2:int128) (32,64)]) MOD p_448`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[bignum_of_wordlist; VAL_WORD_SUBWORD_JOIN_64;
           VAL_WORD_AND_HIMASK_32; ARITH] THEN
  MATCH_MP_TAC(MESON[MOD_MULT_ADD]
   `!q. a = q * p + b ==> a MOD p = b MOD p`) THEN
  EXISTS_TAC
   `(val(h0:int64) + 2 EXP 64 * val(h1:int64) + 2 EXP 128 * val(h2:int64) +
     2 EXP 192 * val(h3:int64) MOD 2 EXP 32) +
    (2 EXP 224 + 1) *
    (val h3 DIV 2 EXP 32 + 2 EXP 32 * val(h4:int64) +
     2 EXP 96 * val(h5:int64) + 2 EXP 160 * val(h6:int64))` THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [t; `2 EXP 32`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(h0:int64)`; `val(h1:int64)`; `val(h2:int64)`; `val(h3:int64)`;
    `val(h4:int64)`; `val(h5:int64)`; `val(h6:int64)`] THEN
  REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES] THEN
  REAL_ARITH_TAC);;

(*** The weak folds: with r and b the low 448 bits and the carry of
 *** t + c * (theta + 1), folding b once more into the low 256 bits cannot
 *** carry out, and the result is congruent to 2^448 * c + t.
 ***)

let P448_WEAKFOLD_LEMMA = prove
 (`!c t r0 r1 r2 r3 r4 r5 r6 s0 s1 s2 s3:int64 b d.
        c < 2 EXP 31 /\ t < 2 EXP 448 /\
        bignum_of_wordlist[r0;r1;r2;r3;r4;r5;r6] + 2 EXP 448 * bitval b =
        t + c * (2 EXP 224 + 1) /\
        bignum_of_wordlist[s0;s1;s2;s3] + 2 EXP 256 * bitval d =
        bignum_of_wordlist[r0;r1;r2;r3] + bitval b * (2 EXP 224 + 1)
        ==> bignum_of_wordlist[s0;s1;s2;s3;r4;r5;r6] + (c + bitval b) * p_448 =
            2 EXP 448 * c + t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(4,3)] THEN
  MP_TAC(ISPEC `[r0;r1;r2;r3]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  MP_TAC(ISPEC `[s0;s1;s2;s3]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`bignum_of_wordlist[r4;r5;r6]`,`h:num`) THEN
  SPEC_TAC(`bignum_of_wordlist[r0;r1;r2;r3]`,`l:num`) THEN
  SPEC_TAC(`bignum_of_wordlist[s0;s1;s2;s3]`,`l':num`) THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`b:bool`; `d:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES; p_448] THEN ARITH_TAC);;

(*** The analogous result for the two borrows in the weak subtraction ***)

let P448_WEAKSUB_LEMMA = prove
 (`!m n t r0 r1 r2 r3 r4 r5 r6 s0 s1 s2 s3:int64 b c d.
        m < 2 EXP 448 /\ n < 2 EXP 448 /\ t < 2 EXP 448 /\
        t + n = 2 EXP 448 * bitval b + m /\
        bignum_of_wordlist[r0;r1;r2;r3;r4;r5;r6] + bitval b * (2 EXP 224 + 1) =
        2 EXP 448 * bitval c + t /\
        bignum_of_wordlist[s0;s1;s2;s3] + bitval c * (2 EXP 224 + 1) =
        2 EXP 256 * bitval d + bignum_of_wordlist[r0;r1;r2;r3]
        ==> bignum_of_wordlist[s0;s1;s2;s3;r4;r5;r6] + n =
            m + (bitval b + bitval c) * p_448`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(4,3)] THEN
  MP_TAC(ISPEC `[r0;r1;r2;r3]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  MP_TAC(ISPEC `[s0;s1;s2;s3]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  MP_TAC(ISPEC `[r4;r5;r6]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`bignum_of_wordlist[r4;r5;r6]`,`h:num`) THEN
  SPEC_TAC(`bignum_of_wordlist[r0;r1;r2;r3]`,`l:num`) THEN
  SPEC_TAC(`bignum_of_wordlist[s0;s1;s2;s3]`,`l':num`) THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`b:bool`; `c:bool`; `d:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES; p_448] THEN ARITH_TAC);;

let BITVAL_LT_2EXP31 = prove
 (`!b. bitval b < 2 EXP 31`,
  GEN_TAC THEN MP_TAC(SPEC `b:bool` BITVAL_BOUND) THEN ARITH_TAC);;

let BOUND_WORDLIST_RULE tm =
  CONV_RULE(RAND_CONV(RAND_CONV(REWRITE_CONV[LENGTH] THENC NUM_REDUCE_CONV)))
   (ISPEC tm BIGNUM_OF_WORDLIST_BOUND_LENGTH);;

let VAL_CMOV_2EXP32 = prove
 (`!b. &(val(if b then word 4294967296 else word 0:int64)):real =
       &2 pow 32 * &(bitval b)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The common reduction part of the local multiplication and squaring. It    *)
(* starts with the high half of the product in h0,...,h6 (in registers) and  *)
(* its low half in l0,...,l6 (on the stack) after k steps, and the goal of   *)
(* reaching the end with z == 2^448 * bignum_of_wordlist[h0;...;h6] +        *)
(* bignum_of_wordlist[l0;...;l6] (mod p_448). Apart from the final weak      *)
(* folds this is the reduction of bignum_[mul,sqr]_p448[_alt], whose code    *)
(* sequence is the same in all four functions, only the registers differ.   *)
(* ------------------------------------------------------------------------- *)

let P448_WEAKREDUCE_TAC execth k =
  let sn i = "sum_s" ^ string_of_int (k + i)
  and cn i = "carry_s" ^ string_of_int (k + i) in
  let wl l =
    "bignum_of_wordlist[" ^
    String.concat ";" (map (fun i -> "(" ^ sn i ^ ":int64)") l) ^ "]" in
  let slow = wl (31--37)
  and c = "(" ^ sn 38 ^ ":int64)"
  and cf1 = cn 49 and cf2 = cn 54 in
  let tm s = parse_term s in
  let eqtm = tm("2 EXP 448 * val(" ^ c ^ ") + " ^ slow ^ " =\n\
    bignum_of_wordlist[l0;l1;l2;l3;l4;l5;l6] +\n\
    bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] +\n\
    2 EXP 192 * val(word_and (word 18446744069414584320) (h3:int64)) +\n\
    2 EXP 256 * bignum_of_wordlist[h4;h5;h6] +\n\
    bignum_of_wordlist\n\
     [word_subword (word_join h4 h3:int128) (32,64);\n\
      word_subword (word_join h5 h4:int128) (32,64);\n\
      word_subword (word_join h6 h5:int128) (32,64);\n\
      word_subword (word_join h0 h6:int128) (32,64);\n\
      word_subword (word_join h1 h0:int128) (32,64);\n\
      word_subword (word_join h2 h1:int128) (32,64);\n\
      word_subword (word_join h3 h2:int128) (32,64)]")
  and bndtm = tm("val(" ^ c ^ ") <= 3")
  and wtm1 = tm("&(val(word_shl " ^ c ^ " 32:int64)):real =\n\
                 &2 pow 32 * &(val " ^ c ^ ")")
  and eq1tm = tm(wl (43--49) ^ " + 2 EXP 448 * bitval " ^ cf1 ^ " =\n" ^
                 slow ^ " + val " ^ c ^ " * (2 EXP 224 + 1)")
  and eq2tm = tm(wl (51--54) ^ " + 2 EXP 256 * bitval " ^ cf2 ^ " =\n" ^
                 wl (43--46) ^ " + bitval " ^ cf1 ^ " * (2 EXP 224 + 1)")
  and lemth = SPECL
   ([tm("val " ^ c); tm slow] @
    map (fun i -> tm(sn i ^ ":int64")) ((43--49) @ (51--54)) @
    [tm(cf1 ^ ":bool"); tm(cf2 ^ ":bool")]) P448_WEAKFOLD_LEMMA in

  (*** The fold, giving 2^448 * c + t ***)

  X86_ACCSTEPS_TAC execth ([k+17] @ ((k+19)--(k+38))) ((k+1)--(k+38)) THEN
  SUBGOAL_THEN eqtm MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_BITVAL]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  DISCH_THEN(fun eth ->
    SUBGOAL_THEN bndtm ASSUME_TAC THENL
     [MP_TAC(MATCH_MP (ARITH_RULE
       `2 EXP 448 * c + t = r ==> r < 2 EXP 448 * 4 ==> c <= 3`) eth) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CONG; P448_FOLD_LEMMA; SYM eth]) THEN

  (*** The two weak folds of the top carry ***)

  X86_STEPS_TAC execth ((k+39)--(k+42)) THEN
  X86_ACCSTEPS_TAC execth ((k+43)--(k+49)) ((k+43)--(k+49)) THEN
  X86_STEPS_TAC execth [k+50] THEN
  X86_ACCSTEPS_TAC execth ((k+51)--(k+54)) ((k+51)--(k+54)) THEN
  X86_STEPS_TAC execth ((k+55)--(k+62)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_LEXPAND_CONV)) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC ("s" ^ string_of_int (k+62)) THEN

  (*** The values of the multiples of 2^32 in the two chains ***)

  SUBGOAL_THEN wtm1 (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD_SHL; DIMINDEX_64; REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC MOD_LT THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> concl th = bndtm)) THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_CMOV_2EXP32]) THEN

  (*** The two chains as equations, then the overall result ***)

  SUBGOAL_THEN eq1tm ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN eq2tm ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC lemth THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = bndtm)) THEN ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD]];;

(* ------------------------------------------------------------------------- *)
(* Level 1: the local field multiplication and squaring. They are like     *)
(* the library bignum_{mul,sqr}_p448, but omit the final correction,         *)
(* giving a 7-word result that is congruent modulo p_448 but not reduced.  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MUL_P448_CORRECT = time prove
 (`!z x y a b pc stackpointer.
        ALL (nonoverlapping (stackpointer,64))
            [(word pc,0x3c6f); (z,8 * 7); (x,8 * 7); (y,8 * 7)] /\
        nonoverlapping (z,8 * 7) (word pc,0x3c6f)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
                  read RIP s = word(pc + 0x3428) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = a /\
                  bignum_from_memory (y,7) s = b)
             (\s. read RIP s = word (pc + 0x38b1) /\
                  (bignum_from_memory (z,7) s == a * b) (mod p_448))
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                         memory :> bytes(stackpointer,64)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `a:num`; `b:num`;
    `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Digitize and simulate the initial multiplication ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (x,7) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_" `bignum_from_memory (y,7) s0` THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (1--169) (1--169) THEN

  (*** Systematic names for the high and low halves of the product ***)

  REABBREV_TAC `h0 = read R15 s169` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h1 = read R8 s169` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h2 = read R9 s169` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h3 = read R10 s169` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h4 = read R11 s169` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h5 = read R12 s169` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h6 = read R13 s169` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l0 = read (memory :> bytes64 stackpointer) s169` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l1 = read (memory :> bytes64 (word_add stackpointer (word 8))) s169` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l2 = read (memory :> bytes64 (word_add stackpointer (word 16))) s169` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l3 = read (memory :> bytes64 (word_add stackpointer (word 24))) s169` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l4 = read (memory :> bytes64 (word_add stackpointer (word 32))) s169` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l5 = read (memory :> bytes64 (word_add stackpointer (word 40))) s169` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l6 = read (memory :> bytes64 (word_add stackpointer (word 48))) s169` THEN
  POP_ASSUM SUBST_ALL_TAC THEN

  (*** Show that the core multiplication operation is correct ***)

  SUBGOAL_THEN
   `2 EXP 448 * bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] +
    bignum_of_wordlist[l0;l1;l2;l3;l4;l5;l6] = a * b`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`896`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The reduction ***)

  P448_WEAKREDUCE_TAC CURVE448_X448_EXEC 169);;

let LOCAL_MUL_P448_SUBR_CORRECT = time prove
 (`!z x y a b pc stackpointer returnaddress.
        ALL (nonoverlapping (z,8 * 7))
            [(word pc,0x3c6f); (word_sub stackpointer (word 64),72)] /\
        ALL (nonoverlapping (word_sub stackpointer (word 64),64))
            [(word pc,0x3c6f); (x,8 * 7); (y,8 * 7)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
                  read RIP s = word(pc + 0x3424) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = a /\
                  bignum_from_memory (y,7) s = b)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (bignum_from_memory (z,7) s == a * b) (mod p_448))
             (MAYCHANGE [RIP; RSP; RAX; RBX; RCX; RDX; RBP; RSI; RDI; R8; R9;
                         R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`,
  X86_ADD_RETURN_STACK_TAC CURVE448_X448_EXEC
    LOCAL_MUL_P448_CORRECT `[]:((x86state,(64)word)component)list` 64);;

let LOCAL_SQR_P448_CORRECT = time prove
 (`!z x n pc stackpointer.
        ALL (nonoverlapping (stackpointer,64))
            [(word pc,0x3c6f); (z,8 * 7); (x,8 * 7)] /\
        nonoverlapping (z,8 * 7) (word pc,0x3c6f)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
                  read RIP s = word(pc + 0x38ba) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = word (pc + 0x3c6a) /\
                  (bignum_from_memory (z,7) s == n EXP 2) (mod p_448))
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                         memory :> bytes(stackpointer,64)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Digitize and simulate the initial squaring ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (x,7) s0` THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (1--128) (1--128) THEN

  (*** Systematic names for the high and low halves of the square ***)

  REABBREV_TAC `h0 = read R15 s128` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h1 = read R8 s128` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h2 = read R9 s128` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h3 = read R10 s128` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h4 = read R11 s128` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h5 = read R12 s128` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h6 = read R13 s128` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l0 = read (memory :> bytes64 stackpointer) s128` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l1 = read (memory :> bytes64 (word_add stackpointer (word 8))) s128` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l2 = read (memory :> bytes64 (word_add stackpointer (word 16))) s128` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l3 = read (memory :> bytes64 (word_add stackpointer (word 24))) s128` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l4 = read (memory :> bytes64 (word_add stackpointer (word 32))) s128` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l5 = read (memory :> bytes64 (word_add stackpointer (word 40))) s128` THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC
   `l6 = read (memory :> bytes64 (word_add stackpointer (word 48))) s128` THEN
  POP_ASSUM SUBST_ALL_TAC THEN

  (*** Show that the core squaring operation is correct ***)

  SUBGOAL_THEN
   `2 EXP 448 * bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] +
    bignum_of_wordlist[l0;l1;l2;l3;l4;l5;l6] = n EXP 2`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`896`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [EXPAND_TAC "n" THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The reduction ***)

  P448_WEAKREDUCE_TAC CURVE448_X448_EXEC 128);;

let LOCAL_SQR_P448_SUBR_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        ALL (nonoverlapping (z,8 * 7))
            [(word pc,0x3c6f); (word_sub stackpointer (word 64),72)] /\
        ALL (nonoverlapping (word_sub stackpointer (word 64),64))
            [(word pc,0x3c6f); (x,8 * 7)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
                  read RIP s = word(pc + 0x38b6) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (bignum_from_memory (z,7) s == n EXP 2) (mod p_448))
             (MAYCHANGE [RIP; RSP; RAX; RBX; RCX; RDX; RBP; RSI; RDI; R8; R9;
                         R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`,
  X86_ADD_RETURN_STACK_TAC CURVE448_X448_EXEC
    LOCAL_SQR_P448_CORRECT `[]:((x86state,(64)word)component)list` 64);;

(* ------------------------------------------------------------------------- *)
(* Local variables in the main frame, as offsets from RSP.                   *)
(* ------------------------------------------------------------------------- *)

let lvs =
 ["scalar", [`RSP`;`0`];
  "x", [`RSP`;`56`];
  "dm", [`RSP`;`112`];
  "zm", [`RSP`;`168`];
  "sm", [`RSP`;`168`];
  "dpro", [`RSP`;`168`];
  "sn", [`RSP`;`224`];
  "dn", [`RSP`;`280`];
  "e", [`RSP`;`280`];
  "dmsn", [`RSP`;`336`];
  "p", [`RSP`;`336`];
  "zn", [`RSP`;`392`];
  "xm", [`RSP`;`448`];
  "dnsm", [`RSP`;`448`];
  "spro", [`RSP`;`448`];
  "xn", [`RSP`;`504`];
  "s", [`RSP`;`504`];
  "d", [`RSP`;`560`]];;

(* ------------------------------------------------------------------------- *)
(* Instances of add_p448w.                                                   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ADD_P448W_TAC =
  X86_MACRO_SIM_ABBREV_TAC curve448_x448_tmc 37 lvs
   `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
      !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 7)) t = m
      ==>
      !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 7)) t = n
      ==>
      nonoverlapping (word pc,0x3c6f) (word_add (read p3 t) (word n3),8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
                read RIP s = pcin /\
                read RSP s = read RSP t /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 7)) s =
                m /\
                read(memory :> bytes(word_add (read p2 t) (word n2),8 * 7)) s =
                n)
           (\s. read RIP s = pcout /\
                (read(memory :> bytes(word_add (read p3 t) (word n3),8 * 7))
                   s == m + n) (mod p_448))
        (MAYCHANGE [RIP; RAX; RBX; RCX; R8; R9; R10; R11; R12; R13; R14] ,,
         MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 7)] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC [5;7;9;11;13;15;17] (1--17) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC [18] THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (19--25) (19--25) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC [26] THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (27--30) (27--30) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (31--37) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s37" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_CMOV_2EXP32]) THEN
  SUBGOAL_THEN
   `m + n =
    2 EXP 448 * bitval carry_s17 +
    bignum_of_wordlist[sum_s5;sum_s7;sum_s9;sum_s11;sum_s13;sum_s15;sum_s17] /\
    bignum_of_wordlist[sum_s19;sum_s20;sum_s21;sum_s22;sum_s23;sum_s24;sum_s25] +
    2 EXP 448 * bitval carry_s25 =
    bignum_of_wordlist[sum_s5;sum_s7;sum_s9;sum_s11;sum_s13;sum_s15;sum_s17] +
    bitval carry_s17 * (2 EXP 224 + 1) /\
    bignum_of_wordlist[sum_s27;sum_s28;sum_s29;sum_s30] +
    2 EXP 256 * bitval carry_s30 =
    bignum_of_wordlist[sum_s19;sum_s20;sum_s21;sum_s22] +
    bitval carry_s25 * (2 EXP 224 + 1)`
  MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP P448_WEAKFOLD_LEMMA o
    CONJ (SPEC `carry_s17:bool` BITVAL_LT_2EXP31) o
    CONJ (BOUND_WORDLIST_RULE
      `[sum_s5;sum_s7;sum_s9;sum_s11;sum_s13;sum_s15;sum_s17]:int64 list`)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Instances of sub_p448w.                                                   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_SUB_P448W_TAC =
  X86_MACRO_SIM_ABBREV_TAC curve448_x448_tmc 37 lvs
   `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
      !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 7)) t = m
      ==>
      !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 7)) t = n
      ==>
      nonoverlapping (word pc,0x3c6f) (word_add (read p3 t) (word n3),8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
                read RIP s = pcin /\
                read RSP s = read RSP t /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 7)) s =
                m /\
                read(memory :> bytes(word_add (read p2 t) (word n2),8 * 7)) s =
                n)
           (\s. read RIP s = pcout /\
                (&(read(memory :> bytes(word_add (read p3 t) (word n3),8 * 7))
                    s):int == &m - &n) (mod &p_448))
        (MAYCHANGE [RIP; RAX; RBX; RCX; R8; R9; R10; R11; R12; R13; R14] ,,
         MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 7)] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC [5;7;9;11;13;15;17] (1--17) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC [18] THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (19--25) (19--25) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC [26] THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (27--30) (27--30) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (31--37) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s37" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_CMOV_2EXP32]) THEN
  SUBGOAL_THEN `m < 2 EXP 448 /\ n < 2 EXP 448` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    CONJ_TAC THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[sum_s5;sum_s7;sum_s9;sum_s11;sum_s13;sum_s15;sum_s17] +
    n = 2 EXP 448 * bitval carry_s17 + m /\
    bignum_of_wordlist[sum_s19;sum_s20;sum_s21;sum_s22;sum_s23;sum_s24;sum_s25] +
    bitval carry_s17 * (2 EXP 224 + 1) =
    2 EXP 448 * bitval carry_s25 +
    bignum_of_wordlist[sum_s5;sum_s7;sum_s9;sum_s11;sum_s13;sum_s15;sum_s17] /\
    bignum_of_wordlist[sum_s27;sum_s28;sum_s29;sum_s30] +
    bitval carry_s25 * (2 EXP 224 + 1) =
    2 EXP 256 * bitval carry_s30 +
    bignum_of_wordlist[sum_s19;sum_s20;sum_s21;sum_s22]`
  MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP P448_WEAKSUB_LEMMA o
    CONJ (ASSUME `m < 2 EXP 448`) o CONJ (ASSUME `n < 2 EXP 448`) o
    CONJ (BOUND_WORDLIST_RULE
      `[sum_s5;sum_s7;sum_s9;sum_s11;sum_s13;sum_s15;sum_s17]:int64 list`)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `(&):num->int`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Instances of cmadd_p448w (actually there is only one constant, 39082).    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CMADD_P448W_TAC =
  X86_MACRO_SIM_ABBREV_TAC curve448_x448_tmc 46 lvs
   `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
     !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 7)) t = m
     ==>
     !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 7)) t = n
     ==>
      nonoverlapping (word pc,0x3c6f) (word_add (read p3 t) (word n3),8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
                read RIP s = pcin /\
                read RSP s = read RSP t /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 7)) s =
                m /\
                read(memory :> bytes(word_add (read p2 t) (word n2),8 * 7)) s =
                n)
           (\s. read RIP s = pcout /\
                (read(memory :> bytes(word_add (read p3 t) (word n3),8 * 7))
                   s == 39082 * m + n) (mod p_448))
        (MAYCHANGE [RIP; RAX; RBX; RCX; RDX;
                    R8; R9; R10; R11; R12; R13; R14; R15] ,,
         MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 7)] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (2--23) (1--23) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (24--27) THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (28--34) (28--34) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC [35] THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC (36--39) (36--39) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (40--46) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s46" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_CMOV_2EXP32]) THEN
  SUBGOAL_THEN
   `39082 * m + n =
    2 EXP 448 * val(sum_s23:int64) +
    bignum_of_wordlist[sum_s16;sum_s17;sum_s18;sum_s19;sum_s20;sum_s21;sum_s22]`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(sum_s23:int64) < 2 EXP 31` ASSUME_TAC THENL
   [SUBGOAL_THEN `39082 * m + n < 39083 * 2 EXP 448` MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      FIRST_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `&(val(word_shl (sum_s23:int64) 32)):real = &2 pow 32 * &(val sum_s23)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD_SHL; DIMINDEX_64; REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(sum_s23:int64) < 2 EXP 31` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[sum_s28;sum_s29;sum_s30;sum_s31;sum_s32;sum_s33;sum_s34] +
    2 EXP 448 * bitval carry_s34 =
    bignum_of_wordlist[sum_s16;sum_s17;sum_s18;sum_s19;sum_s20;sum_s21;sum_s22] +
    val(sum_s23:int64) * (2 EXP 224 + 1) /\
    bignum_of_wordlist[sum_s36;sum_s37;sum_s38;sum_s39] +
    2 EXP 256 * bitval carry_s39 =
    bignum_of_wordlist[sum_s28;sum_s29;sum_s30;sum_s31] +
    bitval carry_s34 * (2 EXP 224 + 1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP P448_WEAKFOLD_LEMMA o
    CONJ (ASSUME `val(sum_s23:int64) < 2 EXP 31`) o
    CONJ (BOUND_WORDLIST_RULE
           `[sum_s16;sum_s17;sum_s18;sum_s19;sum_s20;sum_s21;sum_s22]:int64 list`)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Instances of mux_7.                                                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MUX_7_TAC =
  X86_MACRO_SIM_ABBREV_TAC curve448_x448_tmc 21 lvs
   `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
     !b. read ZF t = b
     ==>
     !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 7)) t = m
     ==>
     !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 7)) t = n
     ==>
      nonoverlapping (word pc,0x3c6f) (word_add (read p3 t) (word n3),8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
                read RIP s = pcin /\
                read RSP s = read RSP t /\
                read ZF s = b /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 7)) s =
                m /\
                read(memory :> bytes(word_add (read p2 t) (word n2),8 * 7)) s =
                n)
           (\s. read RIP s = pcout /\
                read(memory :> bytes(word_add (read p3 t) (word n3),8 * 7)) s =
                (if b then n else m))
        (MAYCHANGE [RIP; RAX] ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 7)])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (1--21) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Instances of the calls to the local multiplication and squaring.          *)
(* ------------------------------------------------------------------------- *)

let PROLOGUE_SUBROUTINE_SIM_TAC corth inargs outarg m inouts =
  let main_tac =
     X86_SUBROUTINE_SIM_ABBREV_TAC
      (curve448_x448_tmc,CURVE448_X448_EXEC,0,
       curve448_x448_tmc,corth)
      inargs outarg
  and k = length inouts + 1 in
  W(fun (asl,w) ->
    let dvar = mk_var(hd inouts,`:num`) in
    let dvar' =
      variant (rev_itlist (union o frees o concl o snd) asl []) dvar in
    let pcs = tryfind
      (find_term (can (term_match [] `read PC s`)) o concl o snd) asl in
    let sname = name_of(rand pcs) in
    let n = int_of_string (String.sub sname 1 (String.length sname - 1)) in
    X86_STEPS_TAC CURVE448_X448_EXEC ((n+1)--(n+m+k)) THEN
    main_tac (name_of dvar') (n+m+k+1));;

let LOCAL_MUL_P448_TAC =
  PROLOGUE_SUBROUTINE_SIM_TAC LOCAL_MUL_P448_SUBR_CORRECT
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read (memory :> bytes(read RSI s,8 * 7)) s`;
    `read (memory :> bytes(read RDX s,8 * 7)) s`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]
   `read (memory :> bytes(read RDI s,8 * 7)) s'`;;

let LOCAL_SQR_P448_TAC =
  PROLOGUE_SUBROUTINE_SIM_TAC LOCAL_SQR_P448_SUBR_CORRECT
   [`read RDI s`; `read RSI s`;
    `read (memory :> bytes(read RSI s,8 * 7)) s`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]
   `read (memory :> bytes(read RDI s,8 * 7)) s'`;;

(* ------------------------------------------------------------------------- *)
(* Instance of the inlined modular inverse.                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MODINV_TAC =
 X86_SUBROUTINE_SIM_TAC
  (curve448_x448_tmc,
   CURVE448_X448_EXEC,
   0x1912,
   (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p448_tmc] THENC TRIM_LIST_CONV)
   `TRIM_LIST (17,18) bignum_inv_p448_tmc`,
   CORE_INV_P448_CORRECT)
  [`read RDI s`; `read RSI s`;
   `read (memory :> bytes(read RSI s,8 * 7)) s`;
   `pc + 0x1912`; `read RSP s`];;

(* ------------------------------------------------------------------------- *)
(* The swapping-based Montgomery ladder more abstractly.                     *)
(* ------------------------------------------------------------------------- *)

(*** This version has the i = 0 split to handle the short-cut of the
 *** 448th bit, where the values are not exactly the same as the usual
 *** ladder, just projectively equivalent to them.
 ***)

let flipladder448 = define
 `flipladder448 x n 0 = ((&1,&0),(&x rem &p_448,&1)) /\
  flipladder448 x n (i + 1) =
        let (x2,z2),(x3,z3) = flipladder448 x n i in
        montgomery_xzdouble curve448
          (if ODD(n DIV 2 EXP (448 - (i + 1))) <=> ODD(n DIV 2 EXP (448 - i))
           then (x2,z2) else (x3,z3)),
        (if i = 0 then (&x rem &p_448,&1)
         else montgomery_xzdiffadd curve448 (&x,&1) (x2,z2) (x3,z3))`;;

let ladder448_x2 = define
  `ladder448_x2 x n i = FST(FST(flipladder448 x n (448 - i)))`;;

let ladder448_z2 = define
  `ladder448_z2 x n i = SND(FST(flipladder448 x n (448 - i)))`;;

let ladder448_x3 = define
  `ladder448_x3 x n i = FST(SND(flipladder448 x n (448 - i)))`;;

let ladder448_z3 = define
  `ladder448_z3 x n i = SND(SND(flipladder448 x n (448 - i)))`;;

let deproject448 = define
 `deproject448 (x,z) =
   (x * (if p_448 divides z then 0 else inverse_mod p_448 z))
   MOD p_448`;;

let curve448x_represents = define
 `curve448x_represents (f:A ring) P n (X,Z) <=>
        P IN group_carrier(montgomery_group (curve448x f)) /\
        montgomery_xz f (group_pow (montgomery_group (curve448x f)) P n)
                        (ring_of_int f X,ring_of_int f Z)`;;

let CURVE448X_REPRESENTS_DOUBLE = prove
 (`!(f:A ring) P n Q.
        field f /\ ring_char f = p_448 /\
        curve448x_represents f P n Q
        ==> curve448x_represents f P (2 * n)
                (montgomery_xzdouble curve448 Q)`,
  REWRITE_TAC[FORALL_PAIR_THM; curve448x_represents] THEN
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `P:(A#A)option`; `n:num`; `X:int`; `Z:int`] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  PURE_REWRITE_TAC[curve448x_represents] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_of_num (f:A ring) A_448`; `ring_of_num (f:A ring) 1`;
    `P:(A#A)option`; `n:num`; `ring_of_int f X:A,ring_of_int f Z`]
   MONTGOMERY_XZDOUBLE_GROUP) THEN
  ASM_SIMP_TAC[GSYM curve448x; MONTGOMERY_NONSINGULAR_CURVE448X] THEN
  REWRITE_TAC[RING_OF_NUM; p_448; ARITH_EQ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[montgomery_xzdouble; curve448x; curve448] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RING_OF_INT_REM] THEN
  REWRITE_TAC[GSYM RING_OF_INT_CLAUSES] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM]);;

let CURVE448X_REPRESENTS_DIFFADD_LEFT = prove
 (`!(f:A ring) P n X Qm Qn.
        field f /\ ring_char f = p_448 /\ ~(&p_448 divides X) /\
        curve448x_represents f P 1 (X,&1) /\
        curve448x_represents f P (n + 1) Qm /\
        curve448x_represents f P n Qn
        ==> curve448x_represents f P (2 * n + 1)
                (montgomery_xzdiffadd curve448 (X,&1) Qm Qn)`,
  REWRITE_TAC[FORALL_PAIR_THM; curve448x_represents] THEN
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `P:(A#A)option`; `n:num`; `X:int`;
    `Xm:int`; `Zm:int`; `Xn:int`; `Zn:int`] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  PURE_REWRITE_TAC[curve448x_represents] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_of_num (f:A ring) A_448`; `ring_of_num (f:A ring) 1`;
    `P:(A#A)option`; `n:num`;
    `ring_of_int f X:A,ring_of_int f (&1)`;
    `ring_of_int f Xm:A,ring_of_int f Zm`;
    `ring_of_int f Xn:A,ring_of_int f Zn`]
   MONTGOMERY_XZDIFFADD_GROUP) THEN
  ASM_SIMP_TAC[GSYM curve448x; MONTGOMERY_NONSINGULAR_CURVE448X] THEN
  ASM_REWRITE_TAC[RING_OF_NUM; p_448; ARITH_EQ] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_MOD; p_448] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[GROUP_POW_1];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
  REWRITE_TAC[montgomery_xzdiffadd; curve448x; curve448] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RING_OF_INT_REM] THEN
  REWRITE_TAC[GSYM RING_OF_INT_CLAUSES] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM]);;

let CURVE448X_REPRESENTS_DIFFADD_RIGHT = prove
 (`!(f:A ring) P n X Qm Qn.
        field f /\ ring_char f = p_448 /\ ~(&p_448 divides X) /\
        curve448x_represents f P 1 (X,&1) /\
        curve448x_represents f P n Qm /\
        curve448x_represents f P (n + 1) Qn
        ==> curve448x_represents f P (2 * n + 1)
                (montgomery_xzdiffadd curve448 (X,&1) Qm Qn)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT
   `p /\ q /\ r /\ s /\ t /\ u <=> p /\ q /\ r /\ s /\ u /\ t`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE448X_REPRESENTS_DIFFADD_LEFT) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[montgomery_xzdiffadd; curve448] THEN
  REWRITE_TAC[PAIR_EQ; INTEGER_MOD_RING_CLAUSES] THEN CONJ_TAC THEN
  CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  INT_ARITH_TAC);;

let FLIPLADDER448_MAIN = prove
 (`!(f:A ring) P x n i.
        field f /\ ring_char f = p_448 /\ ~(p_448 divides x) /\
        curve448x_represents f P 1 (&x,&1) /\
        n < 2 EXP 448 /\ n DIV 2 EXP 447 = 1 /\ i <= 448
        ==> curve448x_represents f P (n DIV 2 EXP (448 - i))
                ((if ODD(n DIV 2 EXP (448 - i)) then SND else FST)
                 (flipladder448 x n i)) /\
            curve448x_represents f P (n DIV 2 EXP (448 - i) + 1)
                ((if ODD(n DIV 2 EXP (448 - i)) then FST else SND)
                 (flipladder448 x n i))`,
  REWRITE_TAC[num_divides] THEN REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  INDUCT_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN POP_ASSUM(K ALL_TAC) THEN
    REWRITE_TAC[flipladder448] THEN
    ASM_SIMP_TAC[SUB_0; DIV_LT; ARITH_ODD; ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve448x_represents]) THEN
    SIMP_TAC[curve448x_represents; group_pow] THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_INT_REM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[CURVE448X_GROUP; GSYM curve448x_group] THEN
    REWRITE_TAC[montgomery_xz; RING_OF_INT_1; RING_OF_INT_0] THEN
    REWRITE_TAC[RING_0; RING_1] THEN ASM_MESON_TAC[field];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]] THEN
  REWRITE_TAC[flipladder448; ADD1] THEN
  ASM_SIMP_TAC[ARITH_RULE
     `SUC i <= 448 ==> 448 - i = SUC(448 - (i + 1))`] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] (CONJUNCT2 EXP)] THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `448 - 1 = 447`] THEN
    ASM_SIMP_TAC[DIV_LT; ARITH_RULE `2 EXP 447 * 2 = 2 EXP 448`] THEN
    LET_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    SUBST1_TAC(ARITH_RULE `2 = 2 * 1`) THEN
    ASM_SIMP_TAC[CURVE448X_REPRESENTS_DOUBLE] THEN
    DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve448x_represents]) THEN
    SIMP_TAC[curve448x_represents] THEN ASM_MESON_TAC[RING_OF_INT_REM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  ABBREV_TAC `m = n DIV 2 EXP (448 - (i + 1)) DIV 2` THEN
  MP_TAC(SPECL [`n DIV 2 EXP (448 - (i + 1))`; `2`]
   (CONJUNCT1 DIVISION_SIMP)) THEN
  ASM_REWRITE_TAC[MOD_2_CASES; GSYM NOT_ODD; COND_SWAP] THEN
  MAP_EVERY ABBREV_TAC
   [`b <=> ODD m`; `c <=> ODD(n DIV 2 EXP (448 - (i + 1)))`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MAP_EVERY ASM_CASES_TAC [`b:bool`; `c:bool`] THEN
  ASM_REWRITE_TAC[] THEN LET_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `m * 2 = 2 * m`;
              ARITH_RULE `(2 * m + 1) + 1 = 2 * (m + 1)`] THEN
  ASM_MESON_TAC[CURVE448X_REPRESENTS_DOUBLE;
        CURVE448X_REPRESENTS_DIFFADD_LEFT;
        CURVE448X_REPRESENTS_DIFFADD_RIGHT]);;

let FLIPLADDER448_DEGENERATE = prove
 (`!x n i xm zm xn zn.
        p_448 divides x /\ flipladder448 x n i = (xm,zm),(xn,zn)
        ==> zm = &0 /\ xn = &0`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[num_divides; GSYM INT_REM_EQ_0] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[flipladder448; PAIR_EQ] THENL
   [MESON_TAC[]; REWRITE_TAC[flipladder448; ADD1]] THEN
  REPEAT GEN_TAC THEN LET_TAC THEN
  SUBGOAL_THEN `z2:int = &0 /\ x3:int = &0` MP_TAC THENL
   [ASM_MESON_TAC[]; REPLICATE_TAC 2 (POP_ASSUM(K ALL_TAC))] THEN
  STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[montgomery_xzdouble; curve448; montgomery_xzdouble;
                  PAIR_EQ; montgomery_xzdiffadd; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_SUB_REFL; INT_POW_ZERO;
              ARITH_EQ; INT_REM_ZERO]);;

let DEPROJECT448_LADDER_EVEN = prove
 (`!x n x2 z2.
        n < 2 EXP 448 /\ n DIV 2 EXP 447 = 1 /\ EVEN n /\
        (&x2 == ladder448_x2 x n 0) (mod &p_448) /\
        (&z2 == ladder448_z2 x n 0) (mod &p_448)
        ==> purex448(n,x) = deproject448(x2,z2)`,
  REWRITE_TAC[ladder448_x2; ladder448_z2; SUB_0] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PUREX448_UNIQUE_IMP THEN CONJ_TAC THENL
   [REWRITE_TAC[deproject448; p_448] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:(int#int)ring`; `Q:((int#int)#(int#int))option`] THEN
  STRIP_TAC THEN ASM_CASES_TAC `p_448 divides x` THENL
   [MP_TAC(ISPECL [`x:num`; `n:num`; `448`] FLIPLADDER448_DEGENERATE) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ladder448_x2 x n 0`; `ladder448_z2 x n 0`;
      `ladder448_x3 x n 0`; `ladder448_z3 x n 0`]) THEN
    ASM_REWRITE_TAC[ladder448_x2; ladder448_z2; ladder448_x3; ladder448_z3] THEN
    ASM_REWRITE_TAC[SUB_0] THEN DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    ASM_REWRITE_TAC[deproject448; num_divides; GSYM INT_CONG_0_DIVIDES] THEN
    REWRITE_TAC[MULT_CLAUSES; MOD_0; RING_OF_NUM_0] THEN
    REWRITE_TAC[curve448x_group; curve448x] THEN
    MATCH_MP_TAC MONTGOMERY_XMAP_EQ_0_POW THEN
    ASM_REWRITE_TAC[GSYM curve448x_group; GSYM curve448x; RING_OF_NUM] THEN
    ASM_SIMP_TAC[MONTGOMERY_NONSINGULAR_CURVE448X; RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[p_448; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:(int#int)ring`; `Q:((int#int)#(int#int))option`;
                 `x:num`; `n:num`; `448`]
         FLIPLADDER448_MAIN) THEN
  ASM_REWRITE_TAC[SUB_REFL; EXP; DIV_1; LE_REFL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[curve448x_represents; GROUP_POW_1;
      GSYM curve448x_group; RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[MONTGOMERY_XZ_XMAP; RING_OF_NUM_EQ_0; RING_OF_NUM];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[GSYM NOT_EVEN]] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[curve448x_represents] THEN
  ONCE_REWRITE_TAC[GSYM RING_OF_INT_REM] THEN
  ASM_REWRITE_TAC[GSYM curve448x_group] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o
        GEN_REWRITE_RULE I [GSYM INT_REM_EQ])) THEN
  SUBST1_TAC(SYM(ASSUME `ring_char(f:(int#int)ring) = p_448`)) THEN
  REWRITE_TAC[RING_OF_INT_REM; RING_OF_INT_OF_NUM] THEN
  SPEC_TAC(`group_pow (curve448x_group(f:(int#int)ring)) Q n`,
           `P:((int#int)#(int#int))option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  GEN_REWRITE_TAC RAND_CONV [FORALL_PAIR_THM] THEN
  ASM_SIMP_TAC[montgomery_xmap; montgomery_xz; deproject448;
               RING_OF_NUM_EQ_0; MULT_CLAUSES; MOD_0; RING_OF_NUM_0] THEN
  X_GEN_TAC `y:int#int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBST1_TAC(SYM(ASSUME `ring_char(f:(int#int)ring) = p_448`)) THEN
  REWRITE_TAC[RING_OF_NUM_MOD; RING_OF_NUM_MUL; ring_div] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
  REWRITE_TAC[RING_OF_NUM; GSYM RING_OF_NUM_1] THEN
  ASM_REWRITE_TAC[GSYM RING_OF_NUM_MUL; RING_OF_NUM_EQ] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P448]);;

(* ------------------------------------------------------------------------- *)
(* Overall point operation proof.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE448_X448_CORRECT = time prove
 (`!res scalar n point X pc stackpointer.
    ALL (nonoverlapping (stackpointer,712))
        [(word pc,0x3c6f); (res,56); (scalar,56); (point,56)] /\
    nonoverlapping (res,56) (word pc,0x3c6f)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
              read RIP s = word(pc + 0x11) /\
              read RSP s = word_add stackpointer (word 72) /\
              C_ARGUMENTS [res; scalar; point] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_from_memory (point,7) s = X)
         (\s. read RIP s = word (pc + 0x3412) /\
              bignum_from_memory (res,7) s = rfcx448(n,X))
         (MAYCHANGE [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP;
                     R8; R9; R10; R11; R12; R13; R14; R15] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,56);
                     memory :> bytes(stackpointer,712)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n_input:num`; `point:int64`; `X:num`;
    `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN

  (*** The input X is < 2^448, and nn is the modified scalar ***)

  BIGNUM_TERMRANGE_TAC `7` `X:num` THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(RAND_CONV NUM_MULT_CONV))) THEN
  ABBREV_TAC `nn = 2 EXP 447 + n_input MOD 2 EXP 447 - n_input MOD 4` THEN
  REWRITE_TAC[rfcx448] THEN ASM_SIMP_TAC[MOD_LT] THEN

  (*** Setup of the main loop ***)

  ENSURES_WHILE_ADOWN_TAC `447` `2` `pc + 0x551` `pc + 0xf2d`
   `\i s.
      read RSP s = word_add stackpointer (word 72) /\
      read(memory :> bytes64(word_add stackpointer (word 688))) s = res /\
      read RAX s = word_sub (word i) (word 1) /\
      read(memory :> bytes64(word_add stackpointer (word 696))) s =
      word_sub (word i) (word 1) /\
      bignum_from_memory (word_add stackpointer (word 72),7) s = n_input /\
      bignum_from_memory (word_add stackpointer (word 128),7) s = X /\
      read (memory :> bytes64(word_add stackpointer (word 704))) s =
      word(bitval(ODD(nn DIV 2 EXP i))) /\
      (&(bignum_from_memory(word_add stackpointer (word 576),7) s) ==
       ladder448_x2 X nn i) (mod &p_448) /\
      (&(bignum_from_memory(word_add stackpointer (word 464),7) s) ==
       ladder448_z2 X nn i) (mod &p_448) /\
      (&(bignum_from_memory(word_add stackpointer (word 520),7) s) ==
       ladder448_x3 X nn i) (mod &p_448) /\
      (&(bignum_from_memory(word_add stackpointer (word 240),7) s) ==
       ladder448_z3 X nn i) (mod &p_448)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initial setup, copying of the inputs and doubling ***)

    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 7)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes (point,8 * 7)) s0` THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (1--46) THEN
    SUBGOAL_THEN
     `bignum_from_memory (word_add stackpointer (word 72),7) s46 = n_input /\
      bignum_from_memory (word_add stackpointer (word 128),7) s46 = X /\
      bignum_from_memory (word_add stackpointer (word 520),7) s46 = X /\
      bignum_from_memory (word_add stackpointer (word 240),7) s46 = 1`
    STRIP_ASSUME_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES])] THEN
    LOCAL_SUB_P448W_TAC 0 ["d"; "xm"; "zm"] THEN
    LOCAL_ADD_P448W_TAC 0 ["s"; "xm"; "zm"] THEN
    LOCAL_SQR_P448_TAC 0 ["d"; "d"] THEN
    LOCAL_SQR_P448_TAC 0 ["s"; "s"] THEN
    LOCAL_SUB_P448W_TAC 0 ["p"; "s"; "d"] THEN
    LOCAL_CMADD_P448W_TAC 0 ["e"; "p"; "d"] THEN
    LOCAL_MUL_P448_TAC 0 ["xn"; "s"; "d"] THEN
    LOCAL_MUL_P448_TAC 0 ["zn"; "p"; "e"] THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (69--70) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCARD_STATE_TAC "s70" THEN
    DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[ladder448_x2; ladder448_z2; ladder448_x3; ladder448_z3] THEN
    REWRITE_TAC[flipladder448; ARITH_RULE `448 - 447 = 0 + 1`] THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[SUB_0; ADD_CLAUSES; ARITH_RULE `448 - 1 = 447`] THEN
    SUBGOAL_THEN `nn DIV 2 EXP 448 = 0` SUBST1_TAC THENL
     [EXPAND_TAC "nn" THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `nn DIV 2 EXP 447 = 1` SUBST1_TAC THENL
     [EXPAND_TAC "nn" THEN SIMP_TAC[DIV_ADD; DIVIDES_REFL] THEN
      SIMP_TAC[DIV_LT; ARITH_RULE `x:num < n ==> x - k < n`;
               MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      CONV_TAC NUM_REDUCE_CONV;
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV)] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_CONG_REFL; INT_CONG_RREM] THEN
    REWRITE_TAC[montgomery_xzdouble; curve448; A_448] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXP_2]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[num_congruent; GSYM INT_OF_NUM_CLAUSES]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_POW_REM; GSYM INT_MUL_REM]) THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;

    (*** The main loop invariant for the Montgomery ladder ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_BITVAL_EQ_0; EXP; DIV_1] THEN
    GHOST_INTRO_TAC `xn:num`
     `bignum_from_memory (word_add stackpointer (word 576),7)` THEN
    GHOST_INTRO_TAC `zn:num`
     `bignum_from_memory (word_add stackpointer (word 464),7)` THEN
    GHOST_INTRO_TAC `xm:num`
     `bignum_from_memory (word_add stackpointer (word 520),7)` THEN
    GHOST_INTRO_TAC `zm:num`
     `bignum_from_memory(word_add stackpointer (word 240),7)` THEN
    REWRITE_TAC[WORD_RULE `word_sub (word (i + 1)) (word 1) = word i`] THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    LOCAL_SUB_P448W_TAC 0 ["dm"; "xm"; "zm"] THEN
    LOCAL_ADD_P448W_TAC 0 ["sn"; "xn"; "zn"] THEN
    LOCAL_SUB_P448W_TAC 0 ["dn"; "xn"; "zn"] THEN
    LOCAL_ADD_P448W_TAC 0 ["sm"; "xm"; "zm"] THEN
    SUBGOAL_THEN
     `read(memory :> bytes64
       (word_add stackpointer
          (word(72 + 8 * val(word_ushr (word i:int64) 6))))) s4 =
      word(n_input DIV (2 EXP (64 * i DIV 64)) MOD 2 EXP (64 * 1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "n_input" THEN REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGNUM_FROM_MEMORY_DIV; BIGNUM_FROM_MEMORY_MOD] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 447 ==> MIN (7 - i DIV 64) 1 = 1`] THEN
      REWRITE_TAC[BIGNUM_FROM_MEMORY_SING; WORD_VAL] THEN
      VAL_INT64_TAC `i:num` THEN ASM_REWRITE_TAC[VAL_WORD_USHR] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
      ALL_TAC] THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (5--12) THEN
    SUBGOAL_THEN
     `word_and
        (word_ushr (word((n_input DIV 2 EXP (64 * i DIV 64)) MOD 2 EXP 64))
        (val (word(val (word i:int64) MOD 256):byte) MOD 64))
        (word 1:int64) =
      word(bitval(ODD(nn DIV 2 EXP i)))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[WORD_AND_1_BITVAL; MOD_64_CLAUSES] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[BIT_LSB; VAL_WORD_USHR] THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_MOD_REFL] THEN
      REWRITE_TAC[DIV_MOD; DIV_DIV; GSYM EXP_ADD] THEN
      REWRITE_TAC[ARITH_RULE `64 * i DIV 64 + i MOD 64 = i`] THEN
      REWRITE_TAC[ARITH_RULE `64 * i DIV 64 + 64 = i + (64 - i MOD 64)`] THEN
      REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; ODD_MOD_POW2] THEN
      MATCH_MP_TAC(TAUT `p /\ (q <=> q') ==> (p /\ q <=> q')`) THEN
      CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM CONG_MOD_2_ALT] THEN
      EXPAND_TAC "nn" THEN
      SIMP_TAC[DIV_ADD; DIVIDES_EXP_LE_IMP; LT_IMP_LE; ASSUME `i < 447`;
               DIV_EXP; EXP_EQ_0; ARITH_EQ] THEN
      MATCH_MP_TAC(NUMBER_RULE
       `n divides e /\ (y == z) (mod n) ==> (z:num == e + y) (mod n)`) THEN
      ASM_REWRITE_TAC[DIVIDES_2; EVEN_EXP; ARITH_EVEN; SUB_EQ_0; NOT_LE] THEN
      REWRITE_TAC[ARITH_RULE `2 EXP 447 = 4 * 2 EXP 445`; MOD_MULT_MOD] THEN
      REWRITE_TAC[ADD_SUB] THEN
      SUBGOAL_THEN `i = 2 + i - 2` SUBST1_TAC THENL
       [UNDISCH_TAC `2 <= i` THEN ARITH_TAC; REWRITE_TAC[EXP_ADD]] THEN
      REWRITE_TAC[GSYM DIV_DIV; NUM_REDUCE_CONV `2 EXP 2`] THEN
      REWRITE_TAC[ARITH_RULE `(4 * n) DIV 4 = n`] THEN
      MATCH_MP_TAC CONG_DIV2 THEN
      MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `2 EXP 445` THEN
      REWRITE_TAC[CONG_LMOD; CONG_REFL] THEN
      REWRITE_TAC[GSYM(ONCE_REWRITE_RULE[MULT_SYM] (CONJUNCT2 EXP))] THEN
      MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN
      UNDISCH_TAC `i < 447` THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0; WORD_SUB_EQ_0;
      MESON[VAL_WORD_BITVAL; VAL_EQ; EQ_BITVAL]
       `word(bitval b) = word(bitval c) <=> (b <=> c)`]) THEN
    LOCAL_MUX_7_TAC 0 ["d"; "dm"; "dn"] THEN
    LOCAL_MUX_7_TAC 0 ["s"; "sm"; "sn"] THEN
    LOCAL_MUL_P448_TAC 0 ["dnsm"; "sm"; "dn"] THEN
    LOCAL_MUL_P448_TAC 0 ["dmsn"; "sn"; "dm"] THEN
    LOCAL_SQR_P448_TAC 0 ["d"; "d"] THEN
    LOCAL_SUB_P448W_TAC 0 ["dpro"; "dmsn"; "dnsm"] THEN
    LOCAL_ADD_P448W_TAC 0 ["spro"; "dmsn"; "dnsm"] THEN
    LOCAL_SQR_P448_TAC 0 ["s"; "s"] THEN
    LOCAL_SQR_P448_TAC 0 ["dpro"; "dpro"] THEN
    LOCAL_SUB_P448W_TAC 0 ["p"; "s"; "d"] THEN
    LOCAL_SQR_P448_TAC 0 ["xm"; "spro"] THEN
    LOCAL_CMADD_P448W_TAC 0 ["e"; "p"; "d"] THEN
    LOCAL_MUL_P448_TAC 0 ["xn"; "s"; "d"] THEN
    LOCAL_MUL_P448_TAC 0 ["zn"; "p"; "e"] THEN
    LOCAL_MUL_P448_TAC 0 ["zm"; "dpro"; "x"] THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (60--62) THEN
    FIRST_X_ASSUM(MP_TAC o
     check (can (term_match [] `(MAYCHANGE a ,, b) s s'` o concl))) THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN
      ENSURES_FINAL_STATE_TAC THEN MP_TAC th) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
                 ARITH_RULE `i < 447 ==> i < 2 EXP 64`] THEN
    REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN
    DISCARD_STATE_TAC "s62" THEN
    DISCARD_MATCHING_ASSUMPTIONS
     [`aligned a b`; `val(word i) = i`; `nonoverlapping_modulo a b c`] THEN
    REWRITE_TAC[ladder448_x2; ladder448_z2; ladder448_x3; ladder448_z3] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 447 ==> 448 - i = (448 - (i + 1)) + 1`] THEN
    REWRITE_TAC[flipladder448] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 447 ==> ~(448 - (i + 1) = 0)`] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 447 ==> 448 - (448 - (i + 1)) = i + 1`] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 447 ==> 448 - (448 - (i + 1) + 1) = i`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
      [ladder448_x2; ladder448_z2; ladder448_x3; ladder448_z3]) THEN
    LET_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
    REWRITE_TAC[ISPEC `p:bool` EQ_SYM_EQ] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXP_2]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[num_congruent; GSYM INT_OF_NUM_CLAUSES]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_POW_REM; GSYM INT_MUL_REM]) THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    ASM_REWRITE_TAC[montgomery_xzdouble; montgomery_xzdiffadd;
                    curve448; A_448; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN
    REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;

    (*** The trivial loop-back subgoal ***)

    REPEAT STRIP_TAC THEN X86_SIM_TAC CURVE448_X448_EXEC (1--2) THEN
    REWRITE_TAC[COND_RAND; COND_RATOR] THEN
    MATCH_MP_TAC(TAUT `p ==> (if p then T else x)`) THEN
    MATCH_MP_TAC(WORD_ARITH
     `2 < val x /\ val x < 447 ==> 2 <= val(word_sub x (word 1):int64)`) THEN
    VAL_INT64_TAC `i:num` THEN ASM_REWRITE_TAC[];

    ALL_TAC] THEN

  (*** Multiplexing before last doublings ***)

  GHOST_INTRO_TAC `xn:num`
   `bignum_from_memory (word_add stackpointer (word 576),7)` THEN
  GHOST_INTRO_TAC `zn:num`
   `bignum_from_memory (word_add stackpointer (word 464),7)` THEN
  GHOST_INTRO_TAC `xm:num`
   `bignum_from_memory (word_add stackpointer (word 520),7)` THEN
  GHOST_INTRO_TAC `zm:num`
   `bignum_from_memory(word_add stackpointer (word 240),7)` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  LOCAL_MUX_7_TAC 4 ["xn"; "xm"; "xn"] THEN
  LOCAL_MUX_7_TAC 0 ["zn"; "zm"; "zn"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [WORD_SUB_0; VAL_WORD_BITVAL; BITVAL_EQ_0; COND_SWAP]) THEN

  (*** The first doubling to get from nn/4 to nn/2 ***)

  LOCAL_SUB_P448W_TAC 0 ["d"; "xn"; "zn"] THEN
  LOCAL_ADD_P448W_TAC 0 ["s"; "xn"; "zn"] THEN
  LOCAL_SQR_P448_TAC 0 ["d"; "d"] THEN
  LOCAL_SQR_P448_TAC 0 ["s"; "s"] THEN
  LOCAL_SUB_P448W_TAC 0 ["p"; "s"; "d"] THEN
  LOCAL_CMADD_P448W_TAC 0 ["e"; "p"; "d"] THEN
  LOCAL_MUL_P448_TAC 0 ["xn"; "s"; "d"] THEN
  LOCAL_MUL_P448_TAC 0 ["zn"; "p"; "e"] THEN
  MAP_EVERY (fun t -> REABBREV_TAC t THEN POP_ASSUM SUBST_ALL_TAC)
   [`xn2 =
     read(memory :> bytes(word_add stackpointer (word 576),8 * 7)) s28`;
    `zn2 =
     read(memory :> bytes(word_add stackpointer (word 464),8 * 7)) s28`] THEN
  SUBGOAL_THEN `4 divides nn` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[DIVIDES_MOD] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 447 = 4 * 2 EXP 445`; MOD_MULT_MOD] THEN
    REWRITE_TAC[ADD_SUB; GSYM LEFT_ADD_DISTRIB; MOD_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&xn2 == ladder448_x2 X nn 1) (mod &p_448) /\
    (&zn2 == ladder448_z2 X nn 1) (mod &p_448)`
  MP_TAC THENL
   [REWRITE_TAC[ladder448_x2; ladder448_z2; ladder448_x3; ladder448_z3] THEN
    REWRITE_TAC[ARITH_RULE `448 - 1 = (448 - 2) + 1`; flipladder448] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ladder448_x2; ladder448_z2; ladder448_x3; ladder448_z3]) THEN
    LET_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `ODD(nn DIV 2) <=> F` SUBST_ALL_TAC THENL
     [REWRITE_TAC[NOT_ODD; GSYM DIVIDES_2] THEN
      MATCH_MP_TAC DIVIDES_DIVIDES_DIV_IMP THEN ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXP_2]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[num_congruent; GSYM INT_OF_NUM_CLAUSES]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_POW_REM; GSYM INT_MUL_REM]) THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    ASM_REWRITE_TAC[montgomery_xzdouble; montgomery_xzdiffadd;
                    curve448; A_448; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN
    REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
     (fun th -> intersect (frees (concl th))
                [`xn:num`; `zn:num`; `xm:num`; `zm:num`;
                 `xn':num`; `zn':num`; `d:num`; `d':num`;
                 `s:num`; `s':num`; `p:num`; `e:num`] <> []))) THEN
    STRIP_TAC] THEN

  (*** The final doubling to get from nn/2 to nn ***)

  LOCAL_SUB_P448W_TAC 0 ["d"; "xn"; "zn"] THEN
  LOCAL_ADD_P448W_TAC 0 ["s"; "xn"; "zn"] THEN
  LOCAL_SQR_P448_TAC 0 ["d"; "d"] THEN
  LOCAL_SQR_P448_TAC 0 ["s"; "s"] THEN
  LOCAL_SUB_P448W_TAC 0 ["p"; "s"; "d"] THEN
  LOCAL_CMADD_P448W_TAC 0 ["e"; "p"; "d"] THEN
  LOCAL_MUL_P448_TAC 0 ["xn"; "s"; "d"] THEN
  LOCAL_MUL_P448_TAC 0 ["zn"; "p"; "e"] THEN
  SUBGOAL_THEN
   `(&xn == ladder448_x2 X nn 0) (mod &p_448) /\
    (&zn == ladder448_z2 X nn 0) (mod &p_448)`
  MP_TAC THENL
   [REWRITE_TAC[ladder448_x2; ladder448_z2; ladder448_x3; ladder448_z3] THEN
    REWRITE_TAC[ARITH_RULE `448 - 0 = (448 - 1) + 1`; flipladder448] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ladder448_x2; ladder448_z2; ladder448_x3; ladder448_z3]) THEN
    LET_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `nn = 4 * nn DIV 4` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `n = 4 * n DIV 4 <=> n MOD 4 = 0`] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD];
      REWRITE_TAC[ARITH_RULE `(4 * n) DIV 2 = 2 * n`] THEN
      REWRITE_TAC[ODD_MULT; ARITH_ODD; ARITH_EVEN; DIV_1]] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXP_2]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[num_congruent; GSYM INT_OF_NUM_CLAUSES]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_POW_REM; GSYM INT_MUL_REM]) THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    ASM_REWRITE_TAC[montgomery_xzdouble; montgomery_xzdiffadd;
                    curve448; A_448; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN
    REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
     (fun th -> intersect (frees (concl th))
                [`xn2:num`; `zn2:num`;  `d:num`; `d':num`;
                 `s:num`; `s':num`; `p:num`; `e:num`] <> []))) THEN
    STRIP_TAC] THEN

  (*** The inlining of modular inverse ***)

  X86_STEPS_TAC CURVE448_X448_EXEC (51--52) THEN
  LOCAL_MODINV_TAC 53 THEN

  (*** Final multiplication, weakly reduced ***)

  LOCAL_MUL_P448_TAC 0 ["xn"; "xn"; "zn"] THEN

  (*** The final reduction modulo p_448, as in bignum_mod_p448_7 ***)

  BIGNUM_LDIGITIZE_TAC "w_"
   `read (memory :> bytes (word_add stackpointer (word 576),8 * 7)) s58` THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC [61;63;65;67;69;71;73] (59--73) THEN
  SUBGOAL_THEN `carry_s73 <=> p_448 <= xn'` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `p_448 <= xn' <=> 2 EXP 448 <= xn' + 2 EXP 224 + 1`
    SUBST1_TAC THENL [REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "xn'" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  X86_ACCSTEPS_TAC CURVE448_X448_EXEC [78;79;80;81;82;83;84] (74--92) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s92" THEN
  TRANS_TAC EQ_TRANS `xn' MOD p_448` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC
     [`64 * 7`; `if p_448 <= xn' then &xn' - &p_448 else &xn':real`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
      REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      ALL_TAC;
      MP_TAC(SPECL [`xn':num`; `p_448`] MOD_CASES) THEN ANTS_TAC THENL
       [EXPAND_TAC "xn'" THEN TRANS_TAC LTE_TRANS `2 EXP (64 * 7)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH] THEN
          ARITH_TAC;
          REWRITE_TAC[p_448] THEN ARITH_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    ASM_CASES_TAC `p_448 <= xn'` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; GSYM NOT_LE] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    EXPAND_TAC "xn'" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
    REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** Finishing the mathematics ***)

  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG] o check
   (can (term_match [] `(xn' == a) (mod p_448)`) o concl)) THEN
  DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM deproject448] THEN
  MATCH_MP_TAC DEPROJECT448_LADDER_EVEN THEN ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [EXPAND_TAC "nn" THEN ARITH_TAC; ALL_TAC]) THEN
  REWRITE_TAC[GSYM DIVIDES_2] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
        DIVIDES_TRANS)) THEN
  REWRITE_TAC[DIVIDES_MOD] THEN ARITH_TAC);;

let CURVE448_X448_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!res scalar n point X pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 760),760))
        [(word pc,LENGTH curve448_x448_tmc); (scalar,56); (point,56)] /\
    ALL (nonoverlapping (res,56))
        [(word pc,LENGTH curve448_x448_tmc);
         (word_sub stackpointer (word 760),768)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc) curve448_x448_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_from_memory (point,7) s = X)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              bignum_from_memory (res,7) s = rfcx448(n,X))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,56);
                     memory :> bytes(word_sub stackpointer (word 760),760)])`,
  X86_ADD_RETURN_STACK_TAC CURVE448_X448_EXEC
    CURVE448_X448_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 760);;

let CURVE448_X448_SUBROUTINE_CORRECT = time prove
 (`!res scalar n point X pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 760),760))
        [(word pc,LENGTH curve448_x448_mc); (scalar,56); (point,56)] /\
    ALL (nonoverlapping (res,56))
        [(word pc,LENGTH curve448_x448_mc);
         (word_sub stackpointer (word 760),768)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc) curve448_x448_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_from_memory (point,7) s = X)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              bignum_from_memory (res,7) s = rfcx448(n,X))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,56);
                     memory :> bytes(word_sub stackpointer (word 760),760)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE CURVE448_X448_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let curve448_x448_windows_mc = define_from_elf "curve448_x448_windows_mc"
      "x86/curve448/curve448_x448.obj";;

let curve448_x448_windows_tmc = define_trimmed "curve448_x448_windows_tmc" curve448_x448_windows_mc;;

let CURVE448_X448_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n point X pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 784),784))
        [(word pc,LENGTH curve448_x448_windows_tmc); (scalar,56); (point,56)] /\
    ALL (nonoverlapping (res,56))
        [(word pc,LENGTH curve448_x448_windows_tmc);
         (word_sub stackpointer (word 784),792)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc) curve448_x448_windows_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_from_memory (point,7) s = X)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              bignum_from_memory (res,7) s = rfcx448(n,X))
         (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,56);
                     memory :> bytes(word_sub stackpointer (word 784),784)])`,
  let WINDOWS_CURVE448_X448_EXEC =
    X86_MK_EXEC_RULE curve448_x448_windows_tmc
  and baseth =
    X86_SIMD_SHARPEN_RULE CURVE448_X448_NOIBT_SUBROUTINE_CORRECT
    (X86_ADD_RETURN_STACK_TAC CURVE448_X448_EXEC
     CURVE448_X448_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 760) in
  REWRITE_TAC[fst WINDOWS_CURVE448_X448_EXEC] THEN
  REPLICATE_TAC 6 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 784 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  UNDISCH_THEN `read RSP s0 = word_add stackpointer (word 784)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  RULE_ASSUM_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  X86_STEPS_TAC WINDOWS_CURVE448_X448_EXEC (1--6) THEN
  X86_SUBROUTINE_SIM_TAC
   (curve448_x448_windows_tmc,
    WINDOWS_CURVE448_X448_EXEC,
    0x13,curve448_x448_tmc,baseth)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 7)) s`; `read RDX s`;
    `read(memory :> bytes(read RDX s,8 * 7)) s`;
    `pc + 0x13`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 7 THEN
  X86_STEPS_TAC WINDOWS_CURVE448_X448_EXEC (8--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE448_X448_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n point X pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 784),784))
        [(word pc,LENGTH curve448_x448_windows_mc); (scalar,56); (point,56)] /\
    ALL (nonoverlapping (res,56))
        [(word pc,LENGTH curve448_x448_windows_mc);
         (word_sub stackpointer (word 784),792)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc) curve448_x448_windows_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_from_memory (point,7) s = X)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              bignum_from_memory (res,7) s = rfcx448(n,X))
         (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,56);
                     memory :> bytes(word_sub stackpointer (word 784),784)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE CURVE448_X448_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(*** The local multiplication and squaring, as the library functions ***)

let mul_spec,mul_public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mul_p448" subroutine_signatures)
    LOCAL_MUL_P448_CORRECT
    CURVE448_X448_EXEC;;

let LOCAL_MUL_P448_SAFE = time prove
 (`exists f_events.
    forall e z x y pc stackpointer.
        ALL (nonoverlapping (stackpointer,64))
        [word pc,0x3c6f; z,8 * 7; x,8 * 7; y,8 * 7] /\
        nonoverlapping (z,8 * 7) (word pc,0x3c6f)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) curve448_x448_tmc /\
                 read RIP s = word (pc + 0x3428) /\
                 read RSP s = stackpointer /\
                 C_ARGUMENTS [z; x; y] s /\
                 read events s = e)
            (\s.
                 read RIP s = word (pc + 0x38b1) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x y z pc stackpointer /\
                      memaccess_inbounds e2
                      [x,56; y,56; z,56; stackpointer,64]
                      [z,56; stackpointer,64]))
            (MAYCHANGE
             [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI; R8; R9; R10; R11; R12;
              R13; R14; R15] ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 7); memory :> bytes (stackpointer,64)] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [events])`,
  ASSERT_CONCL_TAC mul_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:mul_public_vars CURVE448_X448_EXEC);;

let sqr_spec,sqr_public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_sqr_p448" subroutine_signatures)
    LOCAL_SQR_P448_CORRECT
    CURVE448_X448_EXEC;;

let LOCAL_SQR_P448_SAFE = time prove
 (`exists f_events.
    forall e z x pc stackpointer.
        ALL (nonoverlapping (stackpointer,64))
        [word pc,0x3c6f; z,8 * 7; x,8 * 7] /\
        nonoverlapping (z,8 * 7) (word pc,0x3c6f)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) curve448_x448_tmc /\
                 read RIP s = word (pc + 0x38ba) /\
                 read RSP s = stackpointer /\
                 C_ARGUMENTS [z; x] s /\
                 read events s = e)
            (\s.
                 read RIP s = word (pc + 0x3c6a) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x z pc stackpointer /\
                      memaccess_inbounds e2 [x,56; z,56; stackpointer,64]
                      [z,56; stackpointer,64]))
            (MAYCHANGE
             [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI; R8; R9; R10; R11; R12;
              R13; R14; R15] ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 7); memory :> bytes (stackpointer,64)] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [events])`,
  ASSERT_CONCL_TAC sqr_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:sqr_public_vars CURVE448_X448_EXEC);;

(*** Simulation of the local subroutines at call sites: the call and the
 *** adjustment of the stack pointer are simulated before, and the
 *** restoring of the stack pointer and the return after.
 ***)

let LOCAL_CALL_SAFETY_TAC (offset,submc) ilist (assump_name:string) (n:int) =
  REMOVE_THEN assump_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (curve448_x448_tmc,CURVE448_X448_EXEC,offset,submc,safety_th)
      ilist n
    THENL [
      EXISTS_E2_TAC(ref
        [`scalar:int64`;`point:int64`;`res:int64`;`pc:num`;
         `stackpointer:int64`;
         (* inside the loop... *)
         `i:num`;
         `f_ev_loop:int64->int64->int64->num->int64->num->(uarch_event)list`]);
      LABEL_TAC assump_name safety_th
    ]);;

let LOCAL_MUL_SAFETY_TAC = LOCAL_CALL_SAFETY_TAC (0,curve448_x448_tmc)
  [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `read RDX s`;
   `pc:num`; `read RSP s`];;

let LOCAL_SQR_SAFETY_TAC = LOCAL_CALL_SAFETY_TAC (0,curve448_x448_tmc)
  [`e:(uarch_event)list`; `read RDI s`; `read RSI s`;
   `pc:num`; `read RSP s`];;

let LOCAL_MODINV_SAFETY_TAC = LOCAL_CALL_SAFETY_TAC
  (0x1912,
   (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p448_tmc] THENC TRIM_LIST_CONV)
   `TRIM_LIST (17,18) bignum_inv_p448_tmc`)
  [`e:(uarch_event)list`; `read RDI s`; `read RSI s`;
   `pc + 0x1912`; `read RSP s`];;

(*** The main function ***)

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "curve448_x448" subroutine_signatures)
    CURVE448_X448_CORRECT
    CURVE448_X448_EXEC;;

let CURVE448_X448_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer.
        ALL (nonoverlapping (stackpointer,712))
        [word pc,0x3c6f; res,56; scalar,56; point,56] /\
        nonoverlapping (res,56) (word pc,0x3c6f)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) curve448_x448_tmc /\
                 read RIP s = word (pc + 17) /\
                 read RSP s = word_add stackpointer (word 72) /\
                 C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = word (pc + 0x3412) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events scalar point res pc stackpointer /\
                      memaccess_inbounds e2
                      [scalar,56; point,56; res,56; stackpointer,712]
                      [res,56; stackpointer,712]))
            (MAYCHANGE
             [RIP; RDI; RSI; RAX; RBX; RCX; RDX; RBP; R8; R9; R10; R11; R12;
              R13; R14; R15] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [events] ,,
             MAYCHANGE
             [memory :> bytes (res,56); memory :> bytes (stackpointer,712)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_MUL_P448_SAFE "H_MUL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_SQR_P448_SAFE "H_SQR_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC CORE_INV_P448_SAFE "H_INV_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(scalar:int64) (point:int64) (res:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_epil scalar point res pc stackpointer)
        (APPEND
          (ENUMERATEL 445 (\i.
            f_ev_loop scalar point res pc stackpointer i))
          (f_ev_prol scalar point res pc stackpointer))
    :(uarch_event)list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN

  (*** Setup of the main loop ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `445` `pc + 0x551` `pc + 0xf37`
   `\i s.
      read RSP s = word_add stackpointer (word 72) /\
      read(memory :> bytes64(word_add stackpointer (word 688))) s = res /\
      read RAX s = word_sub (word (447 - i)) (word 1) /\
      read(memory :> bytes64(word_add stackpointer (word 696))) s =
          word_sub (word (447 - i)) (word 1)` THEN
  REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    (*** The initial doubling ***)

    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (1--124) THEN
    LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 125 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (126--131) THEN
    LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 132 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (133--222) THEN
    LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 223 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (224--230) THEN
    LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 231 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (232--235) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV); ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV); ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The main loop invariant for the Montgomery ladder ***)

    REPEAT STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (1--203) THEN
    LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 204 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (205--211) THEN
    LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 212 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (213--218) THEN
    LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 219 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (220--299) THEN
    LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 300 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (301--306) THEN
    LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 307 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (308--350) THEN
    LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 351 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (352--404) THEN
    LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 405 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (406--412) THEN
    LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 413 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (414--420) THEN
    LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 421 THEN
    X86_STEPS_TAC CURVE448_X448_EXEC (422--428) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [
      REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
      VAL_INT64_TAC `1` THEN VAL_INT64_TAC `447 - i` THEN
      ASM_REWRITE_TAC[DIMINDEX_64] THEN
      GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [COND_RAND] THEN
      SIMPLE_ARITH_TAC;
      ALL_TAC
    ] THEN
    CONJ_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
      [ AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
      [ AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `word (8 * val (word_ushr (word_sub (word (447 - i)) (word 1):int64) 6))
      :int64 = word (8 * (447 - (i + 1)) DIV 2 EXP 6)`
    SUBST_ALL_TAC THENL [
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL [
        ALL_TAC; SIMPLE_ARITH_TAC
      ] THEN
      AP_TERM_TAC THEN REWRITE_TAC[VAL_WORD_USHR] THEN
      IMP_REWRITE_TAC[VAL_WORD;MOD_LT;DIMINDEX_64] THEN CONJ_TAC THENL [
        BINOP_TAC THENL [REFL_TAC;ALL_TAC] THEN
        BINOP_TAC THENL [SIMPLE_ARITH_TAC; REFL_TAC];
        SIMPLE_ARITH_TAC
      ];
      ALL_TAC
    ] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    ALL_TAC
  ] THEN

  (*** The final doublings, inverse, multiplication and reduction ***)

  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (1--122) THEN
  LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 123 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (124--129) THEN
  LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 130 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (131--220) THEN
  LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 221 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (222--228) THEN
  LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 229 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (230--309) THEN
  LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 310 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (311--316) THEN
  LOCAL_SQR_SAFETY_TAC "H_SQR_SAFE" 317 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (318--407) THEN
  LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 408 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (409--415) THEN
  LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 416 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (417--420) THEN
  LOCAL_MODINV_SAFETY_TAC "H_INV_SAFE" 421 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (422--426) THEN
  LOCAL_MUL_SAFETY_TAC "H_MUL_SAFE" 427 THEN
  X86_STEPS_TAC CURVE448_X448_EXEC (428--463) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBST_ALL_TAC (ARITH_RULE `2 EXP 6 = 64`) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let CURVE448_X448_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 760),760))
        [word pc,LENGTH curve448_x448_tmc; scalar,56; point,56] /\
        ALL (nonoverlapping (res,56))
        [word pc,LENGTH curve448_x448_tmc;
         word_sub stackpointer (word 760),768]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) curve448_x448_tmc /\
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
                      (word_sub stackpointer (word 760))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,56; point,56; res,56;
                       word_sub stackpointer (word 760),768]
                      [res,56; word_sub stackpointer (word 760),760]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,56);
              memory :> bytes (word_sub stackpointer (word 760),760)])`,
  X86_ADD_RETURN_STACK_TAC CURVE448_X448_EXEC
    CURVE448_X448_SAFE `[RBX; RBP; R12; R13; R14; R15]` 760
  THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let CURVE448_X448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 760),760))
        [word pc,LENGTH curve448_x448_mc; scalar,56; point,56] /\
        ALL (nonoverlapping (res,56))
        [word pc,LENGTH curve448_x448_mc;
         word_sub stackpointer (word 760),768]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) curve448_x448_mc /\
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
                      (word_sub stackpointer (word 760))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,56; point,56; res,56;
                       word_sub stackpointer (word 760),768]
                      [res,56; word_sub stackpointer (word 760),760]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,56);
              memory :> bytes (word_sub stackpointer (word 760),760)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE CURVE448_X448_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let CURVE448_X448_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 784),784))
        [word pc,LENGTH curve448_x448_windows_tmc; scalar,56; point,56] /\
        ALL (nonoverlapping (res,56))
        [word pc,LENGTH curve448_x448_windows_tmc;
         word_sub stackpointer (word 784),792]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) curve448_x448_windows_tmc /\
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
                      (word_sub stackpointer (word 784))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,56; point,56; res,56;
                       word_sub stackpointer (word 784),792]
                      [res,56; word_sub stackpointer (word 784),784]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,56);
              memory :> bytes (word_sub stackpointer (word 784),784)])`,
  let WINDOWS_CURVE448_X448_EXEC =
    X86_MK_EXEC_RULE curve448_x448_windows_tmc
  and subth =
    X86_SIMD_SHARPEN_RULE CURVE448_X448_NOIBT_SUBROUTINE_SAFE
    (X86_ADD_RETURN_STACK_TAC CURVE448_X448_EXEC
     CURVE448_X448_SAFE `[RBX; RBP; R12; R13; R14; R15]` 760 THEN
    DISCHARGE_SAFETY_PROPERTY_TAC) in

  ASSUME_CALLEE_SAFETY_TAILED_TAC subth "H_CALLEE" THEN

  META_EXISTS_TAC THEN STRIP_TAC THEN (* e *)

  REWRITE_TAC[fst WINDOWS_CURVE448_X448_EXEC] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 784 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  UNDISCH_THEN `read RSP s0 = word_add stackpointer (word 784)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  RULE_ASSUM_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  X86_STEPS_TAC WINDOWS_CURVE448_X448_EXEC (1--6) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
    (curve448_x448_windows_tmc,
      WINDOWS_CURVE448_X448_EXEC,
      0x13,curve448_x448_tmc,subth)
    [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `read RDX s`;
      `pc + 0x13`; `read RSP s`;
      `read (memory :> bytes64 (read RSP s)) s`] 7) THENL [
    EXISTS_E2_TAC(ref [`pc:num`;`stackpointer:int64`]);

    ALL_TAC
  ] THEN
  X86_STEPS_TAC WINDOWS_CURVE448_X448_EXEC (8--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]

  THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let CURVE448_X448_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 784),784))
        [word pc,LENGTH curve448_x448_windows_mc; scalar,56; point,56] /\
        ALL (nonoverlapping (res,56))
        [word pc,LENGTH curve448_x448_windows_mc;
         word_sub stackpointer (word 784),792]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) curve448_x448_windows_mc /\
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
                      (word_sub stackpointer (word 784))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,56; point,56; res,56;
                       word_sub stackpointer (word 784),792]
                      [res,56; word_sub stackpointer (word 784),784]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,56);
              memory :> bytes (word_sub stackpointer (word 784),784)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE CURVE448_X448_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
