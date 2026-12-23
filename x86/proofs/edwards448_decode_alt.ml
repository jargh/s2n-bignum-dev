(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Decoding of compressed form of point on edwards448.                       *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/edwards448.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "x86/proofs/bignum_mul_p448_alt.ml";;
needs "x86/proofs/bignum_sqr_p448_alt.ml";;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "x86/curve448/edwards448_decode_alt.o";;
 ****)

let edwards448_decode_alt_mc = define_assert_from_elf "edwards448_decode_alt_mc" "x86/curve448/edwards448_decode_alt.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x81; 0xec; 0x30; 0x02; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 560)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rcx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rdx) *)
  0x4c; 0x8b; 0x46; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r8) *)
  0x4c; 0x8b; 0x4e; 0x20;  (* MOV (% r9) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x89; 0x4c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r9) *)
  0x4c; 0x8b; 0x56; 0x28;  (* MOV (% r10) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0x54; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r10) *)
  0x4c; 0x8b; 0x5e; 0x30;  (* MOV (% r11) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x89; 0x5c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r11) *)
  0x0f; 0xb6; 0x76; 0x38;  (* MOVZX (% esi) (Memop Byte (%% (rsi,56))) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x48; 0xc1; 0xed; 0x07;  (* SHR (% rbp) (Imm8 (word 7)) *)
  0x83; 0xe6; 0x7f;        (* AND (% esi) (Imm8 (word 127)) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0xbf; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Imm64 (word 4294967296)) *)
  0x48; 0x83; 0xc0; 0x01;  (* ADD (% rax) (Imm8 (word 1)) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x11; 0xf8;        (* ADC (% r8) (% rdi) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x85; 0xf6;              (* TEST (% esi) (% esi) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x4c; 0x0f; 0x45; 0xe0;  (* CMOVNE (% r12) (% rax) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xbd; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3005)) *)
  0x48; 0xc7; 0xc0; 0x56; 0x67; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294928214)) *)
  0x48; 0x89; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% rax) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x89; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% rax) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584319)) *)
  0x48; 0x89; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% rax) *)
  0x48; 0x8d; 0x7c; 0x24; 0x70;
                           (* LEA (% rdi) (%% (rsp,112)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,280)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,168)) *)
  0xe8; 0x8e; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1678)) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x78;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,120))) *)
  0x48; 0x8b; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0xbe; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Imm64 (word 4294967296)) *)
  0x48; 0x83; 0xe8; 0x01;  (* SUB (% rax) (Imm8 (word 1)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0xbf; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edi) (Imm32 (word 0)) *)
  0x48; 0x0f; 0x42; 0xfe;  (* CMOVB (% rdi) (% rsi) *)
  0x48; 0x83; 0xd8; 0x00;  (* SBB (% rax) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x19; 0xf8;        (* SBB (% r8) (% rdi) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x48; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rax) *)
  0x48; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rdx) *)
  0x4c; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r11) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x8b; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x8b; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0xbe; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Imm64 (word 4294967296)) *)
  0x48; 0x83; 0xe8; 0x01;  (* SUB (% rax) (Imm8 (word 1)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0xbf; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edi) (Imm32 (word 0)) *)
  0x48; 0x0f; 0x42; 0xfe;  (* CMOVB (% rdi) (% rsi) *)
  0x48; 0x83; 0xd8; 0x00;  (* SBB (% rax) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x19; 0xf8;        (* SBB (% r8) (% rdi) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x48; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rax) *)
  0x48; 0x89; 0x4c; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rdx) *)
  0x4c; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r11) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x74; 0x24; 0x38;
                           (* LEA (% rsi) (%% (rsp,56)) *)
  0x48; 0x8d; 0x54; 0x24; 0x70;
                           (* LEA (% rdx) (%% (rsp,112)) *)
  0xe8; 0x24; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1316)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,224)) *)
  0x48; 0x8d; 0x74; 0x24; 0x38;
                           (* LEA (% rsi) (%% (rsp,56)) *)
  0xe8; 0xd7; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2519)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,336)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,224)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,168)) *)
  0xe8; 0xf5; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1269)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,224)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0xe8; 0xa5; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2469)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,392)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,224)) *)
  0xe8; 0xc3; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1219)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,392)) *)
  0xe8; 0x73; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2419)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,224)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,392)) *)
  0xe8; 0x91; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1169)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,224)) *)
  0xe8; 0x41; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2369)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,224)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,392)) *)
  0xe8; 0x5f; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1119)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0x03; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 3)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,224)) *)
  0xe8; 0x92; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3474)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,448)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,224)) *)
  0xe8; 0x28; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1064)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0x06; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 6)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,448)) *)
  0xe8; 0x5b; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3419)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,280)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,448)) *)
  0xe8; 0xf1; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 1009)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0x0c; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 12)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0x24; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3364)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,280)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0xba; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 954)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0x18; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 24)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0xed; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3309)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0x83; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 899)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0x30; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 48)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,504)) *)
  0xe8; 0xb6; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3254)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,504)) *)
  0xe8; 0x4c; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 844)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0x60; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 96)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,504)) *)
  0xe8; 0x7f; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3199)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,504)) *)
  0xe8; 0x15; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 789)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0x18; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 24)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,504)) *)
  0xe8; 0x48; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3144)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,280)) *)
  0xe8; 0xde; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 734)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0x06; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 6)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,504)) *)
  0xe8; 0x11; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3089)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,448)) *)
  0xe8; 0xa7; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 679)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,504)) *)
  0xe8; 0x57; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1879)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,224)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,392)) *)
  0xe8; 0x75; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 629)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0xbe; 0xdf; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 223)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,224)) *)
  0xe8; 0xa8; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2984)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,224)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,504)) *)
  0xe8; 0x3e; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 574)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,224)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,224)) *)
  0xe8; 0x21; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 545)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,224)) *)
  0xe8; 0xd1; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1745)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,168)) *)
  0x48; 0x8d; 0x74; 0x24; 0x70;
                           (* LEA (% rsi) (%% (rsp,112)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,168)) *)
  0xe8; 0xf2; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 498)) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x33; 0x44; 0x24; 0x38;
                           (* XOR (% rax) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x8b; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x33; 0x4c; 0x24; 0x40;
                           (* XOR (% rcx) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x33; 0x4c; 0x24; 0x48;
                           (* XOR (% rcx) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x33; 0x4c; 0x24; 0x50;
                           (* XOR (% rcx) (Memop Quadword (%% (rsp,80))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x33; 0x4c; 0x24; 0x58;
                           (* XOR (% rcx) (Memop Quadword (%% (rsp,88))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,208))) *)
  0x48; 0x33; 0x4c; 0x24; 0x60;
                           (* XOR (% rcx) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x33; 0x4c; 0x24; 0x68;
                           (* XOR (% rcx) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 1)) *)
  0x4c; 0x0f; 0x45; 0xe1;  (* CMOVNE (% r12) (% rcx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x0b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x0b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x0b; 0x84; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0x0b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x0b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x0b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,272))) *)
  0xb9; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 0)) *)
  0x48; 0x0f; 0x44; 0xcd;  (* CMOVE (% rcx) (% rbp) *)
  0x49; 0x09; 0xcc;        (* OR (% r12) (% rcx) *)
  0x48; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967295)) *)
  0x48; 0x2b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* SUB (% rdx) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0xc7; 0xc6; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rsi) (Imm32 (word 4294967295)) *)
  0x48; 0x1b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* SBB (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdi) (Imm32 (word 4294967295)) *)
  0x48; 0x1b; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* SBB (% rdi) (Memop Quadword (%% (rsp,240))) *)
  0x49; 0xb8; 0xff; 0xff; 0xff; 0xff; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm64 (word 18446744069414584319)) *)
  0x4c; 0x1b; 0x84; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,248))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,256))) *)
  0x49; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x94; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,264))) *)
  0x49; 0xc7; 0xc3; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,272))) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x48; 0x23; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* AND (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x31; 0xe8;        (* XOR (% rax) (% rbp) *)
  0x48; 0x8b; 0x8c; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x0f; 0x44; 0xd1;  (* CMOVE (% rdx) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x0f; 0x44; 0xf1;  (* CMOVE (% rsi) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x0f; 0x44; 0xf9;  (* CMOVE (% rdi) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,248))) *)
  0x4c; 0x0f; 0x44; 0xc1;  (* CMOVE (% r8) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x0f; 0x44; 0xc9;  (* CMOVE (% r9) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x0f; 0x44; 0xd1;  (* CMOVE (% r10) (% rcx) *)
  0x48; 0x8b; 0x8c; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,272))) *)
  0x4c; 0x0f; 0x44; 0xd9;  (* CMOVE (% r11) (% rcx) *)
  0x48; 0x89; 0x13;        (* MOV (Memop Quadword (%% (rbx,0))) (% rdx) *)
  0x48; 0x89; 0x73; 0x08;  (* MOV (Memop Quadword (%% (rbx,8))) (% rsi) *)
  0x48; 0x89; 0x7b; 0x10;  (* MOV (Memop Quadword (%% (rbx,16))) (% rdi) *)
  0x4c; 0x89; 0x43; 0x18;  (* MOV (Memop Quadword (%% (rbx,24))) (% r8) *)
  0x4c; 0x89; 0x4b; 0x20;  (* MOV (Memop Quadword (%% (rbx,32))) (% r9) *)
  0x4c; 0x89; 0x53; 0x28;  (* MOV (Memop Quadword (%% (rbx,40))) (% r10) *)
  0x4c; 0x89; 0x5b; 0x30;  (* MOV (Memop Quadword (%% (rbx,48))) (% r11) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x89; 0x43; 0x38;  (* MOV (Memop Quadword (%% (rbx,56))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x89; 0x43; 0x40;  (* MOV (Memop Quadword (%% (rbx,64))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x89; 0x43; 0x48;  (* MOV (Memop Quadword (%% (rbx,72))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x89; 0x43; 0x50;  (* MOV (Memop Quadword (%% (rbx,80))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x89; 0x43; 0x58;  (* MOV (Memop Quadword (%% (rbx,88))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x89; 0x43; 0x60;  (* MOV (Memop Quadword (%% (rbx,96))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x89; 0x43; 0x68;  (* MOV (Memop Quadword (%% (rbx,104))) (% rax) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x48; 0x81; 0xc4; 0x30; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 560)) *)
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
  0x48; 0x83; 0xec; 0x40;  (* SUB (% rsp) (Imm8 (word 64)) *)
  0x48; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdi) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x31; 0xff;              (* XOR (% edi) (% edi) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x89; 0x6c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbp) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x89; 0x7c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rdi) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r8) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r9) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x54; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r10) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,48))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r11) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,48))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,48))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,48))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,48))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x31; 0xff;              (* XOR (% edi) (% edi) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,48))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x83; 0xd7; 0x00;  (* ADC (% rdi) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x83; 0xd7; 0x00;  (* ADC (% rdi) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x61; 0x30;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,48))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x4d; 0x89; 0xf8;        (* MOV (% r8) (% r15) *)
  0x49; 0x0f; 0xac; 0xd8; 0x20;
                           (* SHRD (% r8) (% rbx) (Imm8 (word 32)) *)
  0x49; 0x89; 0xd9;        (* MOV (% r9) (% rbx) *)
  0x49; 0x0f; 0xac; 0xe9; 0x20;
                           (* SHRD (% r9) (% rbp) (Imm8 (word 32)) *)
  0x49; 0x89; 0xea;        (* MOV (% r10) (% rbp) *)
  0x49; 0x0f; 0xac; 0xfa; 0x20;
                           (* SHRD (% r10) (% rdi) (Imm8 (word 32)) *)
  0x49; 0x89; 0xfb;        (* MOV (% r11) (% rdi) *)
  0x4d; 0x0f; 0xac; 0xe3; 0x20;
                           (* SHRD (% r11) (% r12) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x4c; 0x0f; 0xac; 0xe8; 0x20;
                           (* SHRD (% rax) (% r13) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x4c; 0x0f; 0xac; 0xf2; 0x20;
                           (* SHRD (% rdx) (% r14) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xf6;        (* MOV (% rsi) (% r14) *)
  0x4c; 0x0f; 0xac; 0xfe; 0x20;
                           (* SHRD (% rsi) (% r15) (Imm8 (word 32)) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x21; 0xf9;        (* AND (% rcx) (% r15) *)
  0x49; 0x01; 0xcf;        (* ADD (% r15) (% rcx) *)
  0xb9; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x48; 0x11; 0xed;        (* ADC (% rbp) (% rbp) *)
  0x48; 0x11; 0xff;        (* ADC (% rdi) (% rdi) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x4c; 0x03; 0x24; 0x24;  (* ADD (% r12) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x08;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x13; 0x74; 0x24; 0x10;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x13; 0x7c; 0x24; 0x18;
                           (* ADC (% r15) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x13; 0x5c; 0x24; 0x20;
                           (* ADC (% rbx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x13; 0x7c; 0x24; 0x30;
                           (* ADC (% rdi) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc4;        (* ADD (% r12) (% r8) *)
  0x4d; 0x11; 0xcd;        (* ADC (% r13) (% r9) *)
  0x4d; 0x11; 0xd6;        (* ADC (% r14) (% r10) *)
  0x4d; 0x11; 0xdf;        (* ADC (% r15) (% r11) *)
  0x48; 0x11; 0xc3;        (* ADC (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x11; 0xf7;        (* ADC (% rdi) (% rsi) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x4c; 0x8d; 0x41; 0x01;  (* LEA (% r8) (%% (rcx,1)) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x49; 0xc1; 0xe1; 0x20;  (* SHL (% r9) (Imm8 (word 32)) *)
  0x4d; 0x01; 0xc4;        (* ADD (% r12) (% r8) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4d; 0x11; 0xcf;        (* ADC (% r15) (% r9) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd7; 0x00;  (* ADC (% rdi) (Imm8 (word 0)) *)
  0x4d; 0x19; 0xc0;        (* SBB (% r8) (% r8) *)
  0x49; 0x83; 0xc0; 0x01;  (* ADD (% r8) (Imm8 (word 1)) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x49; 0xc1; 0xe1; 0x20;  (* SHL (% r9) (Imm8 (word 32)) *)
  0x4d; 0x29; 0xc4;        (* SUB (% r12) (% r8) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x4d; 0x19; 0xcf;        (* SBB (% r15) (% r9) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdf; 0x00;  (* SBB (% rdi) (Imm8 (word 0)) *)
  0x4c; 0x8b; 0x44; 0x24; 0x38;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,56))) *)
  0x4d; 0x89; 0x20;        (* MOV (Memop Quadword (%% (r8,0))) (% r12) *)
  0x4d; 0x89; 0x68; 0x08;  (* MOV (Memop Quadword (%% (r8,8))) (% r13) *)
  0x4d; 0x89; 0x70; 0x10;  (* MOV (Memop Quadword (%% (r8,16))) (% r14) *)
  0x4d; 0x89; 0x78; 0x18;  (* MOV (Memop Quadword (%% (r8,24))) (% r15) *)
  0x49; 0x89; 0x58; 0x20;  (* MOV (Memop Quadword (%% (r8,32))) (% rbx) *)
  0x49; 0x89; 0x68; 0x28;  (* MOV (Memop Quadword (%% (r8,40))) (% rbp) *)
  0x49; 0x89; 0x78; 0x30;  (* MOV (Memop Quadword (%% (r8,48))) (% rdi) *)
  0x48; 0x83; 0xc4; 0x40;  (* ADD (% rsp) (Imm8 (word 64)) *)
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
  0x48; 0x81; 0xec; 0xa8; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 168)) *)
  0x48; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdi) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0x54; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rdx) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rax) *)
  0x48; 0x89; 0x54; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rdx) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rax) *)
  0x48; 0x89; 0x54; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rdx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rax) *)
  0x48; 0x89; 0x54; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rdx) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rax) *)
  0x48; 0x89; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rdx) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rax) *)
  0x48; 0x89; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rdx) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rax) *)
  0x48; 0x89; 0x94; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rdx) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x26;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x89; 0xc5;        (* MOV (% rbp) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x26;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x26;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xc7;        (* MOV (% rdi) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x26;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x26;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x26;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xc2;        (* MOV (% r10) (% rax) *)
  0x49; 0x89; 0xd3;        (* MOV (% r11) (% rdx) *)
  0x48; 0x89; 0x6c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbp) *)
  0x48; 0x89; 0x4c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rcx) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x66; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x66; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x66; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x66; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x66; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x89; 0x7c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rdi) *)
  0x4c; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r8) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x66; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,16))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x66; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x66; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x66; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd5;        (* MOV (% r13) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r10) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x66; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,24))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x66; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x66; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd6;        (* MOV (% r14) (% rdx) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x66; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,32))) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x66; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd7;        (* MOV (% r15) (% rdx) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xf7; 0x66; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,40))) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0xb9; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 0)) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x01; 0xc0;        (* ADD (% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x4d; 0x11; 0xe4;        (* ADC (% r12) (% r12) *)
  0x4d; 0x11; 0xed;        (* ADC (% r13) (% r13) *)
  0x4d; 0x11; 0xf6;        (* ADC (% r14) (% r14) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x48; 0x11; 0xed;        (* ADC (% rbp) (% rbp) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x03; 0x44; 0x24; 0x40;
                           (* ADD (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x13; 0x44; 0x24; 0x48;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x13; 0x44; 0x24; 0x50;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x13; 0x44; 0x24; 0x58;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x13; 0x44; 0x24; 0x60;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x13; 0x44; 0x24; 0x68;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x4c; 0x13; 0x5c; 0x24; 0x70;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x13; 0x64; 0x24; 0x78;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x13; 0xac; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x13; 0xb4; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x13; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* ADC (% r15) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0x13; 0xac; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* ADC (% rbp) (Memop Quadword (%% (rsp,152))) *)
  0x48; 0x13; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x89; 0xf3;        (* MOV (% rbx) (% r14) *)
  0x4c; 0x0f; 0xac; 0xfb; 0x20;
                           (* SHRD (% rbx) (% r15) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xff;        (* MOV (% rdi) (% r15) *)
  0x48; 0x0f; 0xac; 0xef; 0x20;
                           (* SHRD (% rdi) (% rbp) (Imm8 (word 32)) *)
  0x49; 0x89; 0xe8;        (* MOV (% r8) (% rbp) *)
  0x49; 0x0f; 0xac; 0xc8; 0x20;
                           (* SHRD (% r8) (% rcx) (Imm8 (word 32)) *)
  0x49; 0x89; 0xc9;        (* MOV (% r9) (% rcx) *)
  0x4d; 0x0f; 0xac; 0xd9; 0x20;
                           (* SHRD (% r9) (% r11) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xda;        (* MOV (% r10) (% r11) *)
  0x4d; 0x0f; 0xac; 0xe2; 0x20;
                           (* SHRD (% r10) (% r12) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x4c; 0x0f; 0xac; 0xe8; 0x20;
                           (* SHRD (% rax) (% r13) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x4c; 0x0f; 0xac; 0xf2; 0x20;
                           (* SHRD (% rdx) (% r14) (Imm8 (word 32)) *)
  0x48; 0xbe; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rsi) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x21; 0xf6;        (* AND (% rsi) (% r14) *)
  0x49; 0x01; 0xf6;        (* ADD (% r14) (% rsi) *)
  0xbe; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% esi) (Imm32 (word 0)) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x48; 0x11; 0xed;        (* ADC (% rbp) (% rbp) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x48; 0x11; 0xf6;        (* ADC (% rsi) (% rsi) *)
  0x4c; 0x03; 0x1c; 0x24;  (* ADD (% r11) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x13; 0x64; 0x24; 0x08;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x10;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x13; 0x74; 0x24; 0x18;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x13; 0x7c; 0x24; 0x20;
                           (* ADC (% r15) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x13; 0x4c; 0x24; 0x30;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x49; 0x01; 0xdb;        (* ADD (% r11) (% rbx) *)
  0x49; 0x11; 0xfc;        (* ADC (% r12) (% rdi) *)
  0x4d; 0x11; 0xc5;        (* ADC (% r13) (% r8) *)
  0x4d; 0x11; 0xce;        (* ADC (% r14) (% r9) *)
  0x4d; 0x11; 0xd7;        (* ADC (% r15) (% r10) *)
  0x48; 0x11; 0xc5;        (* ADC (% rbp) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x48; 0x8d; 0x5e; 0x01;  (* LEA (% rbx) (%% (rsi,1)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0xc1; 0xe7; 0x20;  (* SHL (% rdi) (Imm8 (word 32)) *)
  0x49; 0x01; 0xdb;        (* ADD (% r11) (% rbx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x11; 0xfe;        (* ADC (% r14) (% rdi) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x83; 0xc3; 0x01;  (* ADD (% rbx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0xc1; 0xe7; 0x20;  (* SHL (% rdi) (Imm8 (word 32)) *)
  0x49; 0x29; 0xdb;        (* SUB (% r11) (% rbx) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x19; 0xfe;        (* SBB (% r14) (% rdi) *)
  0x49; 0x83; 0xdf; 0x00;  (* SBB (% r15) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x5c; 0x24; 0x38;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x89; 0x1b;        (* MOV (Memop Quadword (%% (rbx,0))) (% r11) *)
  0x4c; 0x89; 0x63; 0x08;  (* MOV (Memop Quadword (%% (rbx,8))) (% r12) *)
  0x4c; 0x89; 0x6b; 0x10;  (* MOV (Memop Quadword (%% (rbx,16))) (% r13) *)
  0x4c; 0x89; 0x73; 0x18;  (* MOV (Memop Quadword (%% (rbx,24))) (% r14) *)
  0x4c; 0x89; 0x7b; 0x20;  (* MOV (Memop Quadword (%% (rbx,32))) (% r15) *)
  0x48; 0x89; 0x6b; 0x28;  (* MOV (Memop Quadword (%% (rbx,40))) (% rbp) *)
  0x48; 0x89; 0x4b; 0x30;  (* MOV (Memop Quadword (%% (rbx,48))) (% rcx) *)
  0x48; 0x81; 0xc4; 0xa8; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 168)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x65; 0xfb; 0xff; 0xff;
                           (* CALL (Imm32 (word 4294966117)) *)
  0x48; 0x89; 0xde;        (* MOV (% rsi) (% rbx) *)
  0x48; 0xff; 0xcd;        (* DEC (% rbp) *)
  0x75; 0xf0;              (* JNE (Imm8 (word 240)) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let edwards448_decode_alt_tmc = define_trimmed "edwards448_decode_alt_tmc" edwards448_decode_alt_mc;;

let EDWARDS448_DECODE_ALT_EXEC = X86_MK_EXEC_RULE edwards448_decode_alt_tmc;;

(* ------------------------------------------------------------------------- *)
(* Local subroutines: copies of the library multiplication and squaring,     *)
(* whose subroutine theorems apply directly (sharpened, since the copies     *)
(* leave the vector registers alone), and the repeated squaring nsqr.        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MUL_P448_CORRECT =
  X86_SIMD_SHARPEN_RULE BIGNUM_MUL_P448_ALT_NOIBT_SUBROUTINE_CORRECT
   (X86_PROMOTE_RETURN_STACK_TAC bignum_mul_p448_alt_tmc BIGNUM_MUL_P448_ALT_CORRECT
     `[RBX; RBP; R12; R13; R14; R15]` 112);;

let LOCAL_SQR_P448_CORRECT =
  X86_SIMD_SHARPEN_RULE BIGNUM_SQR_P448_ALT_NOIBT_SUBROUTINE_CORRECT
   (X86_PROMOTE_RETURN_STACK_TAC bignum_sqr_p448_alt_tmc BIGNUM_SQR_P448_ALT_CORRECT
     `[RBX; RBP; R12; R13; R14; R15]` 216);;

let LOCAL_MUL_TAC =
  X86_SUBROUTINE_SIM_TAC
   (edwards448_decode_alt_tmc,EDWARDS448_DECODE_ALT_EXEC,0x799,
    bignum_mul_p448_alt_tmc,LOCAL_MUL_P448_CORRECT)
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RSI s,8 * 7)) s`;
    `read(memory :> bytes(read RDX s,8 * 7)) s`;
    `pc + 0x799`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_SQR_TAC =
  X86_SUBROUTINE_SIM_TAC
   (edwards448_decode_alt_tmc,EDWARDS448_DECODE_ALT_EXEC,0xc5e,
    bignum_sqr_p448_alt_tmc,LOCAL_SQR_P448_CORRECT)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 7)) s`;
    `pc + 0xc5e`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let NSQR_WSUB1 = prove
 (`!k i. i < k ==> word_sub (word (k - i)) (word 1):int64 = word (k - (i + 1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `k - (i + 1) = k - i - 1`] THEN
  GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < k ==> 1 <= k - i`]);;

let LOCAL_NSQR_CORE_CORRECT = time prove
 (`!z k x n pc stackpointer.
        nonoverlapping (word pc,0x1104) (z,8 * 7) /\
        ALL (nonoverlapping (stackpointer,224))
            [(word pc,0x1104); (x,8 * 7); (z,8 * 7)] /\
        1 <= val k
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                  read RIP s = word(pc + 0x10e8) /\
                  read RSP s = word_add stackpointer (word 224) /\
                  C_ARGUMENTS [z; k; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = word (pc + 0x1101) /\
                  bignum_from_memory (z,7) s = (n EXP (2 EXP val k)) MOD p_448)
             (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                         RBX; RBP] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                         memory :> bytes(stackpointer,224)])`,
  X_GEN_TAC `z:int64` THEN W64_GEN_TAC `k:num` THEN
  MAP_EVERY X_GEN_TAC
   [`x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              ALL; BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_WHILE_PUP_TAC `k:num` `pc + 0x10f1` `pc + 0x10ff`
   `\i s. (read RSP s = word_add stackpointer (word 224) /\
           read RBX s = z /\
           read RBP s = word(k - i) /\
           read RSI s = (if i = 0 then x else z) /\
           read (memory :> bytes((if i = 0 then x else z),8 * 7)) s =
           (if i = 0 then n else (n EXP (2 EXP i)) MOD p_448)) /\
          (read ZF s <=> i = k)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LE_1];

    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_0];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (1--2) THEN
    LOCAL_SQR_TAC 3 THEN
    X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NSQR_WSUB1; VAL_WORD_EQ; DIMINDEX_64;
                 ARITH_RULE `k < 2 EXP 64 ==> k - j < 2 EXP 64`] THEN
    CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC[EXP_ADD; EXP_1; EXP_EXP; ADD_CLAUSES] THEN
    ASM_ARITH_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X86_SIM_TAC EDWARDS448_DECODE_ALT_EXEC [1];

    SUBGOAL_THEN `~(k = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[LE_1]; ALL_TAC] THEN
    X86_SIM_TAC EDWARDS448_DECODE_ALT_EXEC [1]]);;

let LOCAL_NSQR_P448_CORRECT = time prove
 (`!z k x n pc stackpointer returnaddress.
        ALL (nonoverlapping (z,8 * 7))
            [(word pc,0x1104);
             (word_sub stackpointer (word 240),248)] /\
        ALL (nonoverlapping (word_sub stackpointer (word 240),240))
            [(word pc,0x1104); (x,8 * 7)] /\
        1 <= val k
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                  read RIP s = word(pc + 0x10e6) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; k; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,7) s = (n EXP (2 EXP val k)) MOD p_448)
             (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
              MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
              MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                memory :> bytes(word_sub stackpointer (word 240),240)])`,
  GEN_X86_ADD_RETURN_STACK_TAC EDWARDS448_DECODE_ALT_EXEC
    LOCAL_NSQR_CORE_CORRECT `[RBX; RBP]` 240 (2,3));;

let LOCAL_NSQR_TAC =
  X86_SUBROUTINE_SIM_TAC
   (edwards448_decode_alt_tmc,EDWARDS448_DECODE_ALT_EXEC,0x0,
    edwards448_decode_alt_tmc,LOCAL_NSQR_P448_CORRECT)
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RDX s,8 * 7)) s`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas to express specification and support proof.        *)
(* ------------------------------------------------------------------------- *)

let ed448_encode = new_definition
  `ed448_encode (X,Y) =
        let x = num_of_int(X rem &p_448)
        and y = num_of_int(Y rem &p_448) in
        2 EXP 455 * x MOD 2 + y`;;

let ed448_validencode = new_definition
  `ed448_validencode n <=>
        ?P. P IN group_carrier edwards448_group /\
            ed448_encode P = n`;;

let ed448_decode = new_definition
 `ed448_decode n =
        @P. P IN group_carrier edwards448_group /\
            ed448_encode P = n`;;

let ED448_D_NONSQUARE = prove
 (`~(?b. (b EXP 2 == d_448) (mod p_448))`,
  MP_TAC EDWARDS_NONSINGULAR_448 THEN
  REWRITE_TAC[edwards_nonsingular; INTEGER_MOD_RING_ROOT_EXISTS;
              INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(&d_448:int = &0) /\ d_448 < p_448`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[INT_OF_NUM_EQ; d_448; p_448] THEN CONV_TAC NUM_REDUCE_CONV;
    MESON_TAC[]]);;

let EDWARDS448_NONZERO_DENOMINATORS = prove
 (`!y. ~(&p_448 divides &d_448 * y pow 2 - &1)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC ED448_D_NONSQUARE THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `?c:int. (c pow 2 == &d_448) (mod &p_448)` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `(p:int) divides d * y pow 2 - &1 ==> ?c. (y * c == &1) (mod p)`)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    UNDISCH_TAC `&p_448 divides &d_448 * y pow 2 - &1` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(X_CHOOSE_TAC `c:int`)] THEN
  EXISTS_TAC `num_of_int(c rem &p_448)` THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `&0:int <= c rem &p_448` ASSUME_TAC THENL
   [REWRITE_TAC[INT_REM_POS_EQ; INT_OF_NUM_EQ; p_448; ARITH_EQ];
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT]] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_EQ]);;

let IN_GROUP_CARRIER_EDWARDS448 = prove
 (`!x y. (x,y) IN group_carrier edwards448_group <=>
         &0 <= x /\ x < &p_448 /\ &0 <= y /\ y < &p_448 /\
         ((&d_448 * y pow 2 - &1) * x pow 2 == y pow 2 - &1) (mod &p_448)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EDWARDS448_GROUP] THEN
  REWRITE_TAC[IN] THEN REWRITE_TAC[edwards_curve] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_448; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[GSYM p_448; GSYM CONJ_ASSOC] THEN REPEAT AP_TERM_TAC THEN
  REWRITE_TAC[e_448] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE);;

let ED448_ENCODE_INJECTIVE = prove
 (`!P Q. P IN group_carrier edwards448_group /\
         Q IN group_carrier edwards448_group
         ==> (ed448_encode P = ed448_encode Q <=> P = Q)`,
  REWRITE_TAC[GSYM INJECTIVE_ON_ALT] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_GROUP_CARRIER_EDWARDS448; IMP_CONJ] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
  X_GEN_TAC `x1:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y1:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `x2:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y2:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ed448_encode; INT_OF_NUM_REM; MOD_LT] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `\x. x MOD 2 EXP 455` th) THEN
    MP_TAC(AP_TERM `\x. x DIV 2 EXP 455` th)) THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `!z. z < p_448 ==> z < 2 EXP 455` MP_TAC THENL
   [REWRITE_TAC[p_448] THEN ARITH_TAC; ASM_SIMP_TAC[MOD_LT; DIV_LT]] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM INT_REM_EQ])) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `(a * x pow 2 == a * y pow 2) (mod p)
    ==> (p:int) divides a * ((x - y) * (x + y))`)) THEN
  SIMP_TAC[PRIME_INT_DIVPROD_EQ; PRIME_P448] THEN
  REWRITE_TAC[EDWARDS448_NONZERO_DENOMINATORS] THEN
  REWRITE_TAC[GSYM INT_CONG; GSYM num_congruent; CONG] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_divides] THEN
  DISCH_THEN(MP_TAC o SPEC `2` o MATCH_MP (NUMBER_RULE
   `p divides x + y
    ==> !q:num. q divides x + y /\ coprime(p,q) ==> p * q divides x + y`)) THEN
  REWRITE_TAC[DIVIDES_2; COPRIME_2; EVEN_ADD] THEN
  ASM_REWRITE_TAC[EVEN_MOD] THEN ANTS_TAC THENL
   [REWRITE_TAC[p_448; ARITH_EVEN; ARITH_ODD];
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE)] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[p_448] THEN ARITH_TAC);;

(* The candidate square root of u / v as in RFC 8032 section 5.2.3          *)

let ED448_DECODE_ROOT = prove
 (`!u v w x e.
        p_448 - 1 = 2 * (2 * e + 1) /\
        (w == u EXP 5 * v EXP 3) (mod p_448) /\
        (x == u EXP 3 * v * w EXP e) (mod p_448)
        ==> ((?X. (v * X EXP 2 == u) (mod p_448)) <=>
             (v * x EXP 2 == u) (mod p_448))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `X:num`); MESON_TAC[]] THEN
  ASM_CASES_TAC `p_448 divides u` THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x == u EXP 3 * v * w EXP e) (mod p_448)`; `p_448 divides u`] THEN
    SPEC_TAC(`w EXP e`,`W:num`) THEN SPEC_TAC(`p_448`,`p:num`) THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(v EXP 4 * X EXP 5,p_448)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LMUL; COPRIME_LEXP; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P448] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (NUMBER_RULE
     `(v * X EXP 2 == u) (mod p)
      ==> (p divides v ==> p divides u) /\ (p divides X ==> p divides u)`)) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`v EXP 4 * X EXP 5`; `p_448`] FERMAT_LITTLE_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_P448] THEN
  SUBGOAL_THEN `(w == (v EXP 4 * X EXP 5) EXP 2) (mod p_448)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(v * X EXP 2 == u) (mod p_448)`;
      `(w == u EXP 5 * v EXP 3) (mod p_448)`] THEN
    SPEC_TAC(`p_448`,`p:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SPECL [`p_448`; `2 * e + 1`] CONG_EXP)) THEN
  REWRITE_TAC[EXP_EXP] THEN REWRITE_TAC[GSYM(ASSUME
   `p_448 - 1 = 2 * (2 * e + 1)`)] THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP CONG_TRANS) THEN
  REWRITE_TAC[EXP_ADD; EXP_1; ONCE_REWRITE_RULE[MULT_SYM] (GSYM EXP_EXP)] THEN
  UNDISCH_TAC `(w == u EXP 5 * v EXP 3) (mod p_448)` THEN
  UNDISCH_TAC `(x == u EXP 3 * v * w EXP e) (mod p_448)` THEN
  SPEC_TAC(`w EXP e`,`W:num`) THEN SPEC_TAC(`p_448`,`p:num`) THEN
  CONV_TAC NUMBER_RULE);;

let ED448_V_COPRIME = prove
 (`!y. coprime(d_448 * y EXP 2 + (p_448 - 1),p_448)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P448] THEN
  MP_TAC(SPEC `&y:int` EDWARDS448_NONZERO_DENOMINATORS) THEN
  REWRITE_TAC[CONTRAPOS_THM; num_divides; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `&(p_448 - 1):int = &p_448 - &1` SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    CONV_TAC INTEGER_RULE]);;

let IN_GROUP_CARRIER_EDWARDS448_NUM = prove
 (`!X y. (&X,&y) IN group_carrier edwards448_group <=>
         X < p_448 /\ y < p_448 /\
         ((d_448 * y EXP 2 + (p_448 - 1)) * X EXP 2 == y EXP 2 + (p_448 - 1))
         (mod p_448)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_CARRIER_EDWARDS448] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; LE_0] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `&(p_448 - 1):int = &p_448 - &1` SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    REPEAT AP_TERM_TAC THEN CONV_TAC INTEGER_RULE]);;

let DIVIDES_LT_2 = prove
 (`!p n. p divides n /\ n < 2 * p ==> n = 0 \/ n = p`,
  REWRITE_TAC[IMP_CONJ; divides; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `n:num`; `q:num`] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  ASM_CASES_TAC `q = 1` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_TAC THEN SUBGOAL_THEN `p * 2 <= p * q` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let ED448_DECODE_LEMMA = prove
 (`!b y x.
        b < 2 /\ y < 2 EXP 455 /\
        (y < p_448
         ==> x < p_448 /\
             ((?X. ((d_448 * y EXP 2 + (p_448 - 1)) * X EXP 2 ==
                    y EXP 2 + (p_448 - 1)) (mod p_448)) <=>
              ((d_448 * y EXP 2 + (p_448 - 1)) * x EXP 2 ==
               y EXP 2 + (p_448 - 1)) (mod p_448)))
        ==> (ed448_validencode (2 EXP 455 * b + y) <=>
             y < p_448 /\
             ((d_448 * y EXP 2 + (p_448 - 1)) * x EXP 2 ==
              y EXP 2 + (p_448 - 1)) (mod p_448) /\
             ~(x = 0 /\ b = 1)) /\
            (ed448_validencode (2 EXP 455 * b + y)
             ==> ed448_decode (2 EXP 455 * b + y) =
                 (&(if x MOD 2 = b then x else p_448 - x),&y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `y:num` ED448_V_COPRIME) THEN
  ABBREV_TAC `V = d_448 * y EXP 2 + (p_448 - 1)` THEN
  ABBREV_TAC `U = y EXP 2 + (p_448 - 1)` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!P. P IN group_carrier edwards448_group /\
        ed448_encode P = 2 EXP 455 * b + y <=>
        ?X. P = (&X,&y) /\ X < p_448 /\ y < p_448 /\
            (V * X EXP 2 == U) (mod p_448) /\ X MOD 2 = b`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`X:int`; `Y:int`] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
      REWRITE_TAC[IN_GROUP_CARRIER_EDWARDS448] THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      MAP_EVERY UNDISCH_TAC [`&0:int <= X`; `&0:int <= Y`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `y0:num` SUBST_ALL_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `x0:num` SUBST_ALL_TAC) THEN
      EXISTS_TAC `x0:num` THEN
      UNDISCH_TAC `ed448_encode (&x0,&y0) = 2 EXP 455 * b + y` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_CLAUSES]) THEN
      ASM_SIMP_TAC[ed448_encode; INT_OF_NUM_REM; MOD_LT; NUM_OF_INT_OF_NUM;
                   LET_DEF; LET_END_DEF] THEN
      SUBGOAL_THEN `y0 < 2 EXP 455` ASSUME_TAC THENL
       [UNDISCH_TAC `y0 < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(fun th ->
        MP_TAC(AP_TERM `\x. x MOD 2 EXP 455` th) THEN
        MP_TAC(AP_TERM `\x. x DIV 2 EXP 455` th)) THEN
      SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
      ASM_SIMP_TAC[MOD_LT; DIV_LT; ADD_CLAUSES] THEN
      DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
        [IN_GROUP_CARRIER_EDWARDS448_NUM]) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x0:num` MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[IN_GROUP_CARRIER_EDWARDS448_NUM] THEN
      ASM_SIMP_TAC[ed448_encode; INT_OF_NUM_REM; MOD_LT; NUM_OF_INT_OF_NUM;
                   LET_DEF; LET_END_DEF]];
    ALL_TAC] THEN
  ASM_CASES_TAC `y < p_448` THENL
   [ALL_TAC; ASM_REWRITE_TAC[ed448_validencode]] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(V * x EXP 2 == U) (mod p_448)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; REWRITE_TAC[ed448_validencode] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN
   `!X. X < p_448 /\ (V * X EXP 2 == U) (mod p_448) <=>
        X = x \/ X = p_448 - x /\ ~(x = 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:num` THEN
    SUBGOAL_THEN `x + (p_448 - x) = p_448` MP_TAC THENL
     [UNDISCH_TAC `x < p_448` THEN ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `k = p_448 - x` THEN DISCH_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `p_448 divides (X + x) * (X + k)` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(V * X EXP 2 == U) (mod p_448)`; `(V * x EXP 2 == U) (mod p_448)`;
          `coprime(V,p_448)`; `x + k = p_448`] THEN
        SPEC_TAC(`p_448`,`p:num`) THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `X + x < 2 * p_448 /\ X + k < 2 * p_448`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_P448] THEN
      DISCH_THEN(DISJ_CASES_THEN
       (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] DIVIDES_LT_2))) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `(V * x EXP 2 == U) (mod p_448)` THEN
      UNDISCH_TAC `x + k = p_448` THEN
      SPEC_TAC(`p_448`,`p:num`) THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p_448 - x) MOD 2 = b <=> ~(x MOD 2 = b)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ODD p_448 /\ ~EVEN p_448` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `b = 0 \/ b = 1` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)] THEN
    REWRITE_TAC[GSYM EVEN_MOD; GSYM ODD_MOD] THEN
    ASM_SIMP_TAC[EVEN_SUB; ODD_SUB; ARITH_RULE `x < p ==> ~(p <= x)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN group_carrier edwards448_group /\
        ed448_encode P = 2 EXP 455 * b + y <=>
        ~(x = 0 /\ b = 1) /\
        P = (&(if x MOD 2 = b then x else p_448 - x),&y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:int#int` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TAUT `a /\ b /\ c /\ d <=> (b /\ c) /\ a /\ d`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; GSYM CONJ_ASSOC] THEN
    REWRITE_TAC[UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `0 MOD 2 = b <=> ~(b = 1)` ASSUME_TAC THENL
     [REWRITE_TAC[MOD_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `x = 0` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ed448_validencode; ed448_decode] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `x = 0 /\ b = 1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXISTS_REFL; SELECT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Correctness proof. The first segment reads the input and                  *)
(* checks it is in range, the second computes the square root                *)
(* and the final result.                                                     *)
(* ------------------------------------------------------------------------- *)

let DECODE_SEG1 = time prove
 (`!z c n pc stackpointer.
        ALL (nonoverlapping (stackpointer,808))
            [(word pc,0x1104); (z,8 * 14); (c,57)] /\
        nonoverlapping (word pc,0x1104) (z,8 * 14)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                  read RIP s = word(pc + 0xb) /\
                  read RSP s = word_add stackpointer (word 248) /\
                  C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                  read RIP s = word (pc + 0x90) /\
                  read RSP s = word_add stackpointer (word 248) /\
                  read RBX s = z /\
                  read RBP s = word(n DIV 2 EXP 455) /\
                  read (memory :> bytes(word_add stackpointer (word 248),8 * 7))
                       s = n MOD 2 EXP 448 /\
                  read R12 s = word(bitval(p_448 <= n MOD 2 EXP 455)))
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                         memory :> bytes(stackpointer,808)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `c:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `read (memory :> bytes(c,57)) s0 =
    read (memory :> bytes(c,8 * 7)) s0 +
    2 EXP 448 * val(read (memory :> bytes8(word_add c (word 56))) s0)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8; READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[ARITH_RULE `57 = 8 * 7 + 1 /\ 448 = 8 * (8 * 7)`] THEN
    REWRITE_TAC[READ_BYTES_COMBINE] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (c,8 * 7)) s0` THEN
  ABBREV_TAC `cb = read (memory :> bytes8(word_add c (word 56))) s0` THEN
  X86_ACCSTEPS_TAC EDWARDS448_DECODE_ALT_EXEC (22--28) (1--32) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s32" THEN
  SUBGOAL_THEN
   `carry_s28 <=>
    p_448 <= bignum_of_wordlist [n_0; n_1; n_2; n_3; n_4; n_5; n_6]`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `p_448 <= bignum_of_wordlist [n_0; n_1; n_2; n_3; n_4; n_5; n_6] <=>
      2 EXP 448 <= bignum_of_wordlist [n_0; n_1; n_2; n_3; n_4; n_5; n_6] +
                   2 EXP 224 + 1`
    SUBST1_TAC THENL [REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_ushr (word_zx (word_zx (cb:byte):int32):int64) 7 =
    word(val cb DIV 2 EXP 7) /\
    val(word_zx (word_zx (word_and
         (word_zx (word_zx (word_zx (cb:byte):int32):int64):int32)
         (word 127)):int64):int32) =
    val cb MOD 2 EXP 7`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  ABBREV_TAC `L = bignum_of_wordlist [n_0; n_1; n_2; n_3; n_4; n_5; n_6]` THEN
  SUBGOAL_THEN `L < 2 EXP 448` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN BOUNDER_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `cb:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  SPEC_TAC(`val(cb:byte)`,`b:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(L + 2 EXP 448 * b) DIV 2 EXP 455 = b DIV 2 EXP 7 /\
    (L + 2 EXP 448 * b) MOD 2 EXP 455 = L + 2 EXP 448 * b MOD 2 EXP 7`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC DIVMOD_UNIQ THEN
    MP_TAC(SPECL [`b:num`; `2 EXP 7`] DIVISION) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(L + 2 EXP 448 * b) MOD 2 EXP 448 = L` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `b:num` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `b MOD 2 EXP 7 = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
  SUBGOAL_THEN `p_448 <= L + 2 EXP 448 * b MOD 2 EXP 7`
   (fun th -> REWRITE_TAC[th; BITVAL_CLAUSES]) THEN
  UNDISCH_TAC `~(b MOD 2 EXP 7 = 0)` THEN REWRITE_TAC[p_448] THEN ARITH_TAC);;

let MINUS_ONE_MOD_LEMMA = prove
 (`!a r. a < p_448 /\ &r:real = &a - &1 + (if a < 1 then &p_448 else &0)
         ==> r = (a + (p_448 - 1)) MOD p_448`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_ARITH `x:real = y - &1 + z <=> x + &1 = y + z`] THEN
  REWRITE_TAC[REAL_OF_NUM_CLAUSES; ADD_CLAUSES] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THENL
   [EXISTS_TAC `0`; EXISTS_TAC `1`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[p_448] THEN ARITH_TAC);;

let DECODE_COND_BITVAL_1 = prove
 (`!c q. (if c then word(bitval q) else word 1):int64 = word(bitval(~c \/ q))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]);;

let DECODE_COND_BITVAL_0 = prove
 (`!c q. (if c then word(bitval q) else word 0):int64 = word(bitval(c /\ q))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]);;

let POWNORM_CONV =
  let th1 = MESON[EXP; MULT_SYM] `!x n. x EXP n * x = x EXP SUC n`
  and th2 = MESON[EXP; MULT_SYM] `!x n. x * x EXP n = x EXP SUC n` in
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  MOD_DOWN_CONV THENC
  REWRITE_CONV[EXP_EXP; GSYM EXP_ADD; th1; th2] THENC
  NUM_REDUCE_CONV;;
let POWNORM_TAC n =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && free_in `w:num` (rand c) && free_in sv (lhand c) &&
       not (is_var (rand c))
    then CONV_RULE(RAND_CONV POWNORM_CONV) th else th);;

let DECODE_CHAIN_TAC =
  let calls = ["sqr",108; "mul",113; "sqr",117; "mul",122; "nsqr",127;
               "mul",132; "nsqr",137; "mul",142; "nsqr",147; "mul",152;
               "nsqr",157; "mul",162; "nsqr",167; "mul",172; "nsqr",177;
               "mul",182; "nsqr",187; "mul",192; "nsqr",197; "mul",202;
               "sqr",206; "mul",211; "nsqr",216; "mul",221] in
  let rec mk prev l =
    match l with
      [] -> ALL_TAC
    | (k,n)::t ->
        let ctac = if k = "sqr" then LOCAL_SQR_TAC n
                   else if k = "mul" then LOCAL_MUL_TAC n
                   else LOCAL_NSQR_TAC n in
        X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC ((prev+1)--(n-1)) THEN
        ctac THEN POWNORM_TAC n THEN mk n t in
  mk 104 calls;;

let DECODE_SEG2 = time prove
 (`!z c n pc stackpointer y b yl.
        ALL (nonoverlapping (stackpointer,808))
            [(word pc,0x1104); (z,8 * 14); (c,57)] /\
        nonoverlapping (word pc,0x1104) (z,8 * 14) /\
        n < 2 EXP 456 /\
        n MOD 2 EXP 455 = y /\ n DIV 2 EXP 455 = b /\ n MOD 2 EXP 448 = yl
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                  read RIP s = word(pc + 0x90) /\
                  read RSP s = word_add stackpointer (word 248) /\
                  read RBX s = z /\
                  read RBP s = word b /\
                  read (memory :> bytes(word_add stackpointer (word 248),8 * 7))
                       s = yl /\
                  read R12 s = word(bitval(p_448 <= y)))
             (\s. read RIP s = word (pc + 0x78d) /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                         memory :> bytes(stackpointer,808)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `c:int64`; `n:num`; `pc:num`; `stackpointer:int64`;
    `y:num`; `b:num`; `yl:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** v = d * y^2 - 1 and u = y^2 - 1 ***)

  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (1--3) THEN LOCAL_SQR_TAC 4 THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (5--18) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 528),8 * 7)) s18 =
    d_448`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[bignum_of_wordlist; d_448] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV);
    ALL_TAC] THEN
  LOCAL_MUL_TAC 19 THEN RULE_ASSUM_TAC(CONV_RULE MOD_DOWN_CONV) THEN

  ABBREV_TAC `vv = (d_448 * yl EXP 2) MOD p_448` THEN
  SUBGOAL_THEN `vv < p_448` ASSUME_TAC THENL
   [EXPAND_TAC "vv" THEN REWRITE_TAC[MOD_LT_EQ; p_448; ARITH_EQ]; ALL_TAC] THEN
  BIGNUM_LDIGITIZE_TAC "v_"
   `read (memory :> bytes (word_add stackpointer (word 360),8 * 7)) s19` THEN
  X86_ACCSTEPS_TAC EDWARDS448_DECODE_ALT_EXEC (28--34) (20--34) THEN
  SUBGOAL_THEN `carry_s34 <=> vv < 1` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [v_0; v_1; v_2; v_3; v_4; v_5; v_6] = vv`)] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  X86_ACCSTEPS_TAC EDWARDS448_DECODE_ALT_EXEC (37--43) (35--50) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 360),8 * 7)) s50 =
    (vv + (p_448 - 1)) MOD p_448`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MINUS_ONE_MOD_LEMMA THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `vv < p_448` THEN COND_CASES_TAC THEN
      POP_ASSUM MP_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_448] THEN REAL_ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    ABBREV_TAC `bb <=> vv < 1` THEN
    REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [v_0; v_1; v_2; v_3; v_4; v_5; v_6] = vv`)] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  ABBREV_TAC `uu = yl EXP 2 MOD p_448` THEN
  SUBGOAL_THEN `uu < p_448` ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[MOD_LT_EQ; p_448; ARITH_EQ]; ALL_TAC] THEN
  BIGNUM_LDIGITIZE_TAC "u_"
   `read (memory :> bytes (word_add stackpointer (word 416),8 * 7)) s50` THEN
  X86_ACCSTEPS_TAC EDWARDS448_DECODE_ALT_EXEC (59--65) (51--65) THEN
  SUBGOAL_THEN `carry_s65 <=> uu < 1` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [u_0; u_1; u_2; u_3; u_4; u_5; u_6] = uu`)] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  X86_ACCSTEPS_TAC EDWARDS448_DECODE_ALT_EXEC (68--74) (66--81) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 304),8 * 7)) s81 =
    (uu + (p_448 - 1)) MOD p_448`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MINUS_ONE_MOD_LEMMA THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `uu < p_448` THEN COND_CASES_TAC THEN
      POP_ASSUM MP_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_448] THEN REAL_ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    ABBREV_TAC `bb <=> uu < 1` THEN
    REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [u_0; u_1; u_2; u_3; u_4; u_5; u_6] = uu`)] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The modular exponentiation to get the candidate root x ***)

  ABBREV_TAC `u = (uu + (p_448 - 1)) MOD p_448` THEN
  ABBREV_TAC `v = (vv + (p_448 - 1)) MOD p_448` THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (82--85) THEN LOCAL_MUL_TAC 86 THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (87--89) THEN LOCAL_SQR_TAC 90 THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (91--94) THEN LOCAL_MUL_TAC 95 THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (96--98) THEN LOCAL_SQR_TAC 99 THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (100--103) THEN LOCAL_MUL_TAC 104 THEN
  RULE_ASSUM_TAC(CONV_RULE MOD_DOWN_CONV) THEN
  REABBREV_TAC
   `w = read (memory :> bytes (word_add stackpointer (word 640),8 * 7))
            s104` THEN
  DECODE_CHAIN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [SYM(NUM_REDUCE_CONV `2 EXP 446 - 2 EXP 222 - 1`)]) THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (222--225) THEN
  LOCAL_MUL_TAC 226 THEN RULE_ASSUM_TAC(CONV_RULE MOD_DOWN_CONV) THEN
  REABBREV_TAC
   `x = read (memory :> bytes (word_add stackpointer (word 472),8 * 7))
            s226` THEN

  (*** Checking v * x^2 = u and x = 0 to get the error indication ***)

  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (227--229) THEN LOCAL_SQR_TAC 230 THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (231--234) THEN
  LOCAL_MUL_TAC 235 THEN RULE_ASSUM_TAC(CONV_RULE MOD_DOWN_CONV) THEN
  BIGNUM_LDIGITIZE_TAC "t_"
   `read (memory :> bytes (word_add stackpointer (word 416),8 * 7)) s235` THEN
  BIGNUM_LDIGITIZE_TAC "uw_"
   `read (memory :> bytes (word_add stackpointer (word 304),8 * 7)) s235` THEN
  BIGNUM_LDIGITIZE_TAC "x_"
   `read (memory :> bytes (word_add stackpointer (word 472),8 * 7)) s235` THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (236--267) THEN

  SUBGOAL_THEN
   `(v * x EXP 2) MOD p_448 = u <=>
    (t_0:int64) = sum_s68 /\ (t_1:int64) = sum_s69 /\
    (t_2:int64) = sum_s70 /\ (t_3:int64) = sum_s71 /\
    (t_4:int64) = sum_s72 /\ (t_5:int64) = sum_s73 /\ (t_6:int64) = sum_s74`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [t_0:int64; t_1; t_2; t_3; t_4; t_5; t_6] =
      (v * x EXP 2) MOD p_448`);
                GSYM(ASSUME
     `bignum_of_wordlist [uw_0:int64; uw_1; uw_2; uw_3; uw_4; uw_5; uw_6] =
      u`)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x = 0 <=>
    (x_0:int64) = word 0 /\ (x_1:int64) = word 0 /\ (x_2:int64) = word 0 /\
    (x_3:int64) = word 0 /\ (x_4:int64) = word 0 /\ (x_5:int64) = word 0 /\
    (x_6:int64) = word 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [x_0:int64; x_1; x_2; x_3; x_4; x_5; x_6] = x`)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read R12 s267`)) THEN
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; WORD_XOR_EQ_0; GSYM CONJ_ASSOC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_iff(concl th) && lhand(concl th) = `x = 0`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_iff(concl th) && lhand(concl th) = `(v * x EXP 2) MOD p_448 = u`)) THEN
  DISCH_TAC THEN

  (*** The computation of p_448 - x and the parity test ***)

  SUBGOAL_THEN `b < 2` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN UNDISCH_TAC `n < 2 EXP 456` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x < p_448` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && rand c = `x:num` &&
         (try fst(dest_const(fst(strip_comb(lhand c)))) = "MOD"
          with Failure _ -> false)
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[MOD_LT_EQ; p_448; ARITH_EQ];
    ALL_TAC] THEN
  X86_ACCSTEPS_TAC EDWARDS448_DECODE_ALT_EXEC [269;271;273;275;277;279;281]
   (268--281) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s269; sum_s271; sum_s273; sum_s275;
                        sum_s277; sum_s279; sum_s281] = p_448 - x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 448` THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN EXPAND_TAC "x" THEN
    REWRITE_TAC[p_448; GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (282--284) THEN
  SUBGOAL_THEN
   `word_xor (word_and (word 1) x_0) (word b):int64 =
    word(bitval(~(x MOD 2 = b)))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_AND_1_BITVAL; BIT_LSB; MOD_2_CASES] THEN
    EXPAND_TAC "x" THEN
    REWRITE_TAC[bignum_of_wordlist; EVEN_MULT; EVEN_ADD; EVEN_EXP] THEN
    CONV_TAC NUM_REDUCE_CONV THEN UNDISCH_TAC `b < 2` THEN
    SPEC_TAC(`b:num`,`b:num`) THEN REWRITE_TAC[GSYM NOT_ODD; COND_SWAP] THEN
    CONV_TAC EXPAND_CASES_CONV THEN COND_CASES_TAC THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV);
    ALL_TAC] THEN

  (*** Final selection, copying of y and return ***)

  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes (word_add stackpointer (word 248),8 * 7)) s284` THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (285--320) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_pair_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[WORD_RULE `word(8 * 7) = word 56`] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_0; WORD_OR_EQ_0; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[COND_SWAP; TAUT `(if p then T else q) <=> p \/ q`] THEN
  DISCARD_STATE_TAC "s320" THEN

  (*** The final mathematics ***)

  SUBGOAL_THEN `word b:int64 = word(bitval(b = 1))` SUBST1_TAC THENL
   [AP_TERM_TAC THEN UNDISCH_TAC `b < 2` THEN SPEC_TAC(`b:num`,`b:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[DECODE_COND_BITVAL_1; DECODE_COND_BITVAL_0;
              WORD_OR_CONDITIONS; WORD_BITVAL_EQ_0; NOT_CLAUSES] THEN
  REWRITE_TAC[MESON[]
   `[if p then x else y] = if p then [x] else [y]`] THEN
  REWRITE_TAC[MESON[]
   `CONS (if p then x else y) (if p then u else v) =
    if p then CONS x u else CONS y v`] THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN ASM_REWRITE_TAC[] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`bignum_of_wordlist l = n`] THEN
  SUBGOAL_THEN `n = 2 EXP 455 * b + y` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b"; "y"] THEN REWRITE_TAC[DIVISION_SIMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `y < 2 EXP 455` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `y < p_448` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`b:num`; `y:num`; `x:num`] ED448_DECODE_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `yl:num = y` SUBST_ALL_TAC THENL
   [TRANS_TAC EQ_TRANS `y MOD 2 EXP 448` THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["yl"; "y"] THEN
      REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `y < p_448` THEN
      REWRITE_TAC[p_448] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. (v * X EXP 2 == u) (mod p_448) <=>
        ((d_448 * y EXP 2 + (p_448 - 1)) * X EXP 2 ==
         y EXP 2 + (p_448 - 1)) (mod p_448)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(v == d_448 * y EXP 2 + (p_448 - 1)) (mod p_448) /\
      (u == y EXP 2 + (p_448 - 1)) (mod p_448)`
    MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["v"; "u"; "vv"; "uu"] THEN
      REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[];
      SPEC_TAC(`d_448 * y EXP 2 + (p_448 - 1)`,`V:num`) THEN
      SPEC_TAC(`y EXP 2 + (p_448 - 1)`,`U:num`) THEN
      SPEC_TAC(`p_448`,`p:num`) THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v * x EXP 2) MOD p_448 = u <=> (v * x EXP 2 == u) (mod p_448)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONG] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MOD_LT THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[MOD_LT_EQ; p_448; ARITH_EQ];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`u:num`; `v:num`; `w:num`; `x:num`;
                `2 EXP 446 - 2 EXP 222 - 1`] ED448_DECODE_ROOT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV;
      EXPAND_TAC "w" THEN REWRITE_TAC[CONG; MOD_MOD_REFL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING;
      EXPAND_TAC "x" THEN REWRITE_TAC[CONG; MOD_MOD_REFL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SPEC_TAC(`w EXP (2 EXP 446 - 2 EXP 222 - 1)`,`W:num`) THEN
      CONV_TAC NUM_RING];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`b:num`; `y:num`; `x:num`] ED448_DECODE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_iff(concl th) &&
       lhand(concl th) = `ed448_validencode (2 EXP 455 * b + y)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    CONV_TAC TAUT;
    STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `(if x MOD 2 = b then x else p_448 - x) < p_448`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(x MOD 2 = b)`; `~(x = 0 /\ b = 1)`; `b < 2`; `x < p_448`] THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ASM_SIMP_TAC[paired; modular_encode; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM;
                 MOD_LT]]);;

let DECODE_RANGE_LEMMA = prove
 (`!n. n < 2 EXP 456 \/ !s c. ~(read (memory :> bytes(c,57)) s = n)`,
  GEN_TAC THEN ASM_CASES_TAC `n < 2 EXP 456` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`c:int64`; `57`; `read memory (s:x86state)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let EDWARDS448_DECODE_ALT_CORRECT = time prove
 (`!z c n pc stackpointer.
        ALL (nonoverlapping (stackpointer,808))
            [(word pc,0x1104); (z,8 * 14); (c,57)] /\
        nonoverlapping (word pc,0x1104) (z,8 * 14)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                  read RIP s = word(pc + 0xb) /\
                  read RSP s = word_add stackpointer (word 248) /\
                  C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. read RIP s = word (pc + 0x78d) /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                         R8; R9; R10; R11; R12] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                         memory :> bytes(stackpointer,808)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `c:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC
   (fun th -> REWRITE_TAC[th; ENSURES_TRIVIAL] THEN NO_TAC)
   (SPEC `n:num` DECODE_RANGE_LEMMA) THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x90`
   `\s. read RSP s = word_add stackpointer (word 248) /\
        read RBX s = z /\
        read RBP s = word(n DIV 2 EXP 455) /\
        read (memory :> bytes(word_add stackpointer (word 248),8 * 7)) s =
        n MOD 2 EXP 448 /\
        read R12 s = word(bitval(p_448 <= n MOD 2 EXP 455))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SOME_FLAGS] DECODE_SEG1) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REWRITE_RULE[SOME_FLAGS] DECODE_SEG2) THEN
    EXISTS_TAC `c:int64` THEN ASM_REWRITE_TAC[]]);;

let EDWARDS448_DECODE_ALT_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z c n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 832),832))
            [(word pc,LENGTH edwards448_decode_alt_tmc); (z,8 * 14); (c,57)] /\
        ALL (nonoverlapping (z,8 * 14))
            [(word pc,LENGTH edwards448_decode_alt_tmc);
             (word_sub stackpointer (word 832),840)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                    memory :> bytes(word_sub stackpointer (word 832),832)])`,
  X86_ADD_RETURN_STACK_TAC
   EDWARDS448_DECODE_ALT_EXEC EDWARDS448_DECODE_ALT_CORRECT
   `[RBX; RBP; R12]` 832);;

let EDWARDS448_DECODE_ALT_SUBROUTINE_CORRECT = time prove
 (`!z c n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 832),832))
            [(word pc,LENGTH edwards448_decode_alt_mc); (z,8 * 14); (c,57)] /\
        ALL (nonoverlapping (z,8 * 14))
            [(word pc,LENGTH edwards448_decode_alt_mc);
             (word_sub stackpointer (word 832),840)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                    memory :> bytes(word_sub stackpointer (word 832),832)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE EDWARDS448_DECODE_ALT_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let edwards448_decode_alt_windows_mc = define_from_elf
  "edwards448_decode_alt_windows_mc"
  "x86/curve448/edwards448_decode_alt.obj";;

let edwards448_decode_alt_windows_tmc = define_trimmed "edwards448_decode_alt_windows_tmc" edwards448_decode_alt_windows_mc;;

let EDWARDS448_DECODE_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z c n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 856),856))
            [(word pc,LENGTH edwards448_decode_alt_windows_tmc); (z,8 * 14); (c,57)] /\
        ALL (nonoverlapping (z,8 * 14))
            [(word pc,LENGTH edwards448_decode_alt_windows_tmc);
             (word_sub stackpointer (word 856),864)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                    memory :> bytes(word_sub stackpointer (word 856),856)])`,
  let WINDOWS_EDWARDS448_DECODE_ALT_EXEC =
    X86_MK_EXEC_RULE edwards448_decode_alt_windows_tmc
  and subth =
   X86_SIMD_SHARPEN_RULE
    (REWRITE_RULE[fst EDWARDS448_DECODE_ALT_EXEC]
      EDWARDS448_DECODE_ALT_NOIBT_SUBROUTINE_CORRECT)
    (X86_ADD_RETURN_STACK_TAC
     EDWARDS448_DECODE_ALT_EXEC EDWARDS448_DECODE_ALT_CORRECT
     `[RBX; RBP; R12]` 832) in
  REWRITE_TAC[fst WINDOWS_EDWARDS448_DECODE_ALT_EXEC] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 856 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS; C_RETURN;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC WINDOWS_EDWARDS448_DECODE_ALT_EXEC (1--5) THEN
  X86_SUBROUTINE_SIM_TAC
   (edwards448_decode_alt_windows_tmc,
    WINDOWS_EDWARDS448_DECODE_ALT_EXEC,
    0x10,edwards448_decode_alt_tmc,subth)
     [`read RDI s`; `read RSI s`;
      `read (memory :> bytes (read RSI s,57)) s`;
      `pc + 0x10`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      6 THEN
  X86_STEPS_TAC WINDOWS_EDWARDS448_DECODE_ALT_EXEC (7--9) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let EDWARDS448_DECODE_ALT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z c n pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 856),856))
            [(word pc,LENGTH edwards448_decode_alt_windows_mc); (z,8 * 14); (c,57)] /\
        ALL (nonoverlapping (z,8 * 14))
            [(word pc,LENGTH edwards448_decode_alt_windows_mc);
             (word_sub stackpointer (word 856),864)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) edwards448_decode_alt_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                    memory :> bytes(word_sub stackpointer (word 856),856)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE EDWARDS448_DECODE_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let LOCAL_MUL_P448_SAFE =
  X86_SIMD_SHARPEN_RULE BIGNUM_MUL_P448_ALT_NOIBT_SUBROUTINE_SAFE
   (X86_PROMOTE_RETURN_STACK_TAC bignum_mul_p448_alt_tmc BIGNUM_MUL_P448_ALT_SAFE
     `[RBX; RBP; R12; R13; R14; R15]` 112 THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

let LOCAL_SQR_P448_SAFE =
  X86_SIMD_SHARPEN_RULE BIGNUM_SQR_P448_ALT_NOIBT_SUBROUTINE_SAFE
   (X86_PROMOTE_RETURN_STACK_TAC bignum_sqr_p448_alt_tmc BIGNUM_SQR_P448_ALT_SAFE
     `[RBX; RBP; R12; R13; R14; R15]` 216 THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

let LOCAL_NSQR_CORE_SAFE = time prove
 (`exists f_events.
       forall e z k x pc stackpointer.
           nonoverlapping (word pc,0x1104) (z,8 * 7) /\
           ALL (nonoverlapping (stackpointer,224))
               [(word pc,0x1104); (x,8 * 7); (z,8 * 7)] /\
           1 <= val k
           ==> ensures x86
               (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                    read RIP s = word (pc + 0x10e8) /\
                    read RSP s = word_add stackpointer (word 224) /\
                    C_ARGUMENTS [z; k; x] s /\
                    read events s = e)
               (\s. read RIP s = word (pc + 0x1101) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z k pc stackpointer /\
                         memaccess_inbounds e2
                          [x,56; z,56; stackpointer,224]
                          [z,56; stackpointer,224]))
               (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                           RBX; RBP] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(z,8 * 7);
                           memory :> bytes(stackpointer,224)])`,
  let nsqr_ev =
    [`x:int64`; `z:int64`; `k:int64`; `pc:num`; `stackpointer:int64`;
     `i:num`;
     `f_ev_loop:int64->int64->int64->num->int64->num->(uarch_event)list`;
     `f_ev_loop_pre:int64->int64->int64->num->int64->(uarch_event)list`;
     `f_ev_loop_post:int64->int64->int64->num->int64->(uarch_event)list`] in
  let LOCAL_SQR_SAFETY_TAC (assump_name:string) (n:int) =
    REMOVE_THEN assump_name (fun safety_th ->
      X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
          (edwards448_decode_alt_tmc,EDWARDS448_DECODE_ALT_EXEC,0xc5e,
           bignum_sqr_p448_alt_tmc,safety_th)
          [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `pc + 0xc5e`;
           `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] n
      THENL [EXISTS_E2_TAC(ref nsqr_ev); LABEL_TAC assump_name safety_th]) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_SQR_P448_SAFE "H_SQR" THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (k:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post x z k pc stackpointer)
        (APPEND
          (ENUMERATEL (val k) (f_ev_loop x z k pc stackpointer))
            (f_ev_loop_pre x z k pc stackpointer))
      :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `val (k:int64)` `pc + 0x10f1` `pc + 0x1101`
   `\i s. read RSP s = word_add stackpointer (word 224) /\
          read RBX s = z /\
          read RBP s = word(val (k:int64) - i) /\
          read RSI s = (if i = 0 then x else z)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_0; WORD_VAL] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ABBREV_TAC `xin:int64 = if i = 0 then x else z` THEN
    SUBGOAL_THEN
     `nonoverlapping_modulo (2 EXP 64) (val (stackpointer:int64),224)
                                       (val (xin:int64),8 * 7)`
    ASSUME_TAC THENL
     [EXPAND_TAC "xin" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (1--2) THEN
    LOCAL_SQR_SAFETY_TAC "H_SQR" 3 THEN
    X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (4--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[NSQR_WSUB1] THEN
    SUBGOAL_THEN `val(word(val(k:int64) - (i + 1)):int64) = val k - (i + 1)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      MP_TAC(ISPEC `k:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `~(k - (i + 1) = 0) <=> i + 1 < k`] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `xin:int64`)) THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
    CONJ_TAC THENL
     [PURE_REWRITE_TAC[APPEND_NIL; CONJUNCT1 APPEND] THEN
      REWRITE_TAC[APPEND_ASSOC] THEN
      GEN_REWRITE_TAC RAND_CONV [ENUMERATEL_ADD1] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN UNIFY_F_EVENTS_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i = 0` THEN
    FIRST_ASSUM(fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

let LOCAL_NSQR_P448_SAFE = time prove
 (`exists f_events.
       forall e z k x pc stackpointer returnaddress.
           ALL (nonoverlapping (z,8 * 7))
               [(word pc,0x1104);
                (word_sub stackpointer (word 240),248)] /\
           ALL (nonoverlapping (word_sub stackpointer (word 240),240))
               [(word pc,0x1104); (x,8 * 7)] /\
           1 <= val k
           ==> ensures x86
               (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                    read RIP s = word (pc + 0x10e6) /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; k; x] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z k pc
                               (word_sub stackpointer (word 240))
                               returnaddress /\
                         memaccess_inbounds e2
                          [x,56; z,56;
                           word_sub stackpointer (word 240),248]
                          [z,56; word_sub stackpointer (word 240),240]))
               (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
                MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(z,8 * 7);
                  memory :> bytes(word_sub stackpointer (word 240),240)])`,
  GEN_X86_ADD_RETURN_STACK_TAC EDWARDS448_DECODE_ALT_EXEC
    LOCAL_NSQR_CORE_SAFE `[RBX; RBP]` 240 (2,3) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let DECODE_SAFETY_TAC off submc insts (assump_name:string) (n:int) =
  REMOVE_THEN assump_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (edwards448_decode_alt_tmc,EDWARDS448_DECODE_ALT_EXEC,off,submc,safety_th)
        (`e:(uarch_event)list` :: insts) n THENL
     [EXISTS_E2_TAC(ref
        [`c:int64`; `z:int64`; `pc:num`; `stackpointer:int64`]);
      LABEL_TAC assump_name safety_th]);;

let LOCAL_MUL_SAFETY_TAC = DECODE_SAFETY_TAC 0x799 bignum_mul_p448_alt_tmc
  [`read RDI s`; `read RSI s`; `read RDX s`; `pc + 0x799`;
   `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] "H_MUL";;

let LOCAL_SQR_SAFETY_TAC = DECODE_SAFETY_TAC 0xc5e bignum_sqr_p448_alt_tmc
  [`read RDI s`; `read RSI s`; `pc + 0xc5e`;
   `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] "H_SQR";;

let LOCAL_NSQR_SAFETY_TAC = DECODE_SAFETY_TAC 0x0 edwards448_decode_alt_tmc
  [`read RDI s`; `read RSI s`; `read RDX s`; `pc:num`;
   `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] "H_NSQR";;

let DECODE_SAFE_CHAIN_TAC =
  let calls = ["sqr",36; "mul",51; "mul",118; "sqr",122; "mul",127;
               "sqr",131; "mul",136; "sqr",140; "mul",145; "sqr",149;
               "mul",154; "nsqr",159; "mul",164; "nsqr",169; "mul",174;
               "nsqr",179; "mul",184; "nsqr",189; "mul",194; "nsqr",199;
               "mul",204; "nsqr",209; "mul",214; "nsqr",219; "mul",224;
               "nsqr",229; "mul",234; "sqr",238; "mul",243; "nsqr",248;
               "mul",253; "mul",258; "sqr",262; "mul",267] in
  let rec mk prev l =
    match l with
      [] -> ALL_TAC
    | (k,n)::t ->
        let ctac = if k = "sqr" then LOCAL_SQR_SAFETY_TAC n
                   else if k = "mul" then LOCAL_MUL_SAFETY_TAC n
                   else LOCAL_NSQR_SAFETY_TAC n in
        X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC ((prev+1)--(n-1)) THEN
        ctac THEN mk n t in
  mk 32 calls;;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "edwards448_decode_alt" subroutine_signatures)
    EDWARDS448_DECODE_ALT_CORRECT
    EDWARDS448_DECODE_ALT_EXEC;;

let EDWARDS448_DECODE_ALT_SAFE = time prove
 (`exists f_events.
       forall e z c pc stackpointer.
           ALL (nonoverlapping (stackpointer,808))
               [(word pc,0x1104); (z,8 * 14); (c,57)] /\
           nonoverlapping (word pc,0x1104) (z,8 * 14)
           ==> ensures x86
               (\s. bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                    read RIP s = word (pc + 0xb) /\
                    read RSP s = word_add stackpointer (word 248) /\
                    C_ARGUMENTS [z; c] s /\
                    read events s = e)
               (\s. read RIP s = word (pc + 0x78d) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events c z pc stackpointer /\
                         memaccess_inbounds e2
                          [c,57; z,112; stackpointer,808]
                          [z,112; stackpointer,808]))
               (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI;
                           R8; R9; R10; R11; R12] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(z,8 * 14);
                           memory :> bytes(stackpointer,808)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_MUL_P448_SAFE "H_MUL" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_SQR_P448_SAFE "H_SQR" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_NSQR_P448_SAFE "H_NSQR" THEN
  META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (1--32) THEN
  DECODE_SAFE_CHAIN_TAC THEN
  X86_STEPS_TAC EDWARDS448_DECODE_ALT_EXEC (268--352) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let EDWARDS448_DECODE_ALT_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z c pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 832),832))
        [word pc,LENGTH edwards448_decode_alt_tmc; z,8 * 14; c,57] /\
        ALL (nonoverlapping (z,8 * 14))
        [word pc,LENGTH edwards448_decode_alt_tmc;
         word_sub stackpointer (word 832),840]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) edwards448_decode_alt_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; c] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events c z pc (word_sub stackpointer (word 832))
                        returnaddress /\
                      memaccess_inbounds e2
                        [c,57; z,112;
                         word_sub stackpointer (word 832),840]
                        [z,112; word_sub stackpointer (word 832),832]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 14);
              memory :> bytes (word_sub stackpointer (word 832),832)])`,
  X86_ADD_RETURN_STACK_TAC
    EDWARDS448_DECODE_ALT_EXEC EDWARDS448_DECODE_ALT_SAFE
    `[RBX; RBP; R12]` 832
  THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let EDWARDS448_DECODE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z c pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 832),832))
        [word pc,LENGTH edwards448_decode_alt_mc; z,8 * 14; c,57] /\
        ALL (nonoverlapping (z,8 * 14))
        [word pc,LENGTH edwards448_decode_alt_mc;
         word_sub stackpointer (word 832),840]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) edwards448_decode_alt_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; c] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events c z pc (word_sub stackpointer (word 832))
                        returnaddress /\
                      memaccess_inbounds e2
                        [c,57; z,112;
                         word_sub stackpointer (word 832),840]
                        [z,112; word_sub stackpointer (word 832),832]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 14);
              memory :> bytes (word_sub stackpointer (word 832),832)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE EDWARDS448_DECODE_ALT_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DECODE_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z c pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 856),856))
        [word pc,LENGTH edwards448_decode_alt_windows_tmc; z,8 * 14; c,57] /\
        ALL (nonoverlapping (z,8 * 14))
        [word pc,LENGTH edwards448_decode_alt_windows_tmc;
         word_sub stackpointer (word 856),864]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) edwards448_decode_alt_windows_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [z; c] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events c z pc (word_sub stackpointer (word 856))
                      returnaddress /\
                      memaccess_inbounds e2
                      [c,57; z,112;
                       word_sub stackpointer (word 856),864]
                      [z,112; word_sub stackpointer (word 856),856]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 14);
              memory :> bytes (word_sub stackpointer (word 856),856)])`,
  let WINDOWS_EDWARDS448_DECODE_ALT_EXEC =
    X86_MK_EXEC_RULE edwards448_decode_alt_windows_tmc
  and subth =
   X86_SIMD_SHARPEN_RULE
    (REWRITE_RULE[fst EDWARDS448_DECODE_ALT_EXEC]
      EDWARDS448_DECODE_ALT_NOIBT_SUBROUTINE_SAFE)
    (X86_ADD_RETURN_STACK_TAC
     EDWARDS448_DECODE_ALT_EXEC EDWARDS448_DECODE_ALT_SAFE
     `[RBX; RBP; R12]` 832 THEN
     DISCHARGE_SAFETY_PROPERTY_TAC) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC subth "H_CALLEE" THEN
  META_EXISTS_TAC THEN STRIP_TAC THEN

  REWRITE_TAC[fst WINDOWS_EDWARDS448_DECODE_ALT_EXEC] THEN
  REPLICATE_TAC 3 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 856 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS; C_RETURN;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC WINDOWS_EDWARDS448_DECODE_ALT_EXEC (1--5) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (edwards448_decode_alt_windows_tmc,
        WINDOWS_EDWARDS448_DECODE_ALT_EXEC,
        0x10,edwards448_decode_alt_tmc,subth)
        [`e:(uarch_event)list`; `read RDI s`; `read RSI s`;
          `pc + 0x10`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
          6) THENL [
    EXISTS_E2_TAC (ref [`stackpointer:int64`;`pc:num`]);
    ALL_TAC
  ] THEN
  X86_STEPS_TAC WINDOWS_EDWARDS448_DECODE_ALT_EXEC (7--9) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let EDWARDS448_DECODE_ALT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z c pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 856),856))
        [word pc,LENGTH edwards448_decode_alt_windows_mc; z,8 * 14; c,57] /\
        ALL (nonoverlapping (z,8 * 14))
        [word pc,LENGTH edwards448_decode_alt_windows_mc;
         word_sub stackpointer (word 856),864]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) edwards448_decode_alt_windows_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [z; c] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events c z pc (word_sub stackpointer (word 856))
                      returnaddress /\
                      memaccess_inbounds e2
                      [c,57; z,112;
                       word_sub stackpointer (word 856),864]
                      [z,112; word_sub stackpointer (word 856),856]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (z,8 * 14);
              memory :> bytes (word_sub stackpointer (word 856),856)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE EDWARDS448_DECODE_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
