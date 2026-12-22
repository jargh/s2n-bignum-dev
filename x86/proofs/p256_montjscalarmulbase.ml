(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-256 generator by a folded signed comb *)
(* (8 blocks of 7 teeth and a top block of 8 teeth, spacing 4) with a        *)
(* precomputed table of affine multiples in Montgomery form, giving the      *)
(* result in Montgomery-Jacobian coordinates. The point operations are local *)
(* routines that also scan the table for the next entry (with AVX2 ).        *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/p256_scalarmulbase_common.ml";;
needs "x86/proofs/bignum_montmul_p256.ml";;
needs "x86/proofs/bignum_montsqr_p256.ml";;

(**** print_literal_relocs_from_elf "x86/p256/p256_montjscalarmulbase.o";;
 ****)

let p256_montjscalarmulbase_body : 'a. int list -> (int list -> 'a) ->
                                   (string * int -> 'a) -> 'a list =
  fun prefix b ADDR -> [b(prefix @ [
  0x41; 0x57;              (* PUSH (% r15) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x81; 0xec; 0x40; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 320)) *)
  0x48; 0x89; 0xbc; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rdi) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x4c; 0x89; 0xc9;        (* MOV (% rcx) (% r9) *)
  0x4c; 0x89; 0xd2;        (* MOV (% rdx) (% r10) *)
  0x4c; 0x89; 0xdd;        (* MOV (% rbp) (% r11) *)
  0x48; 0xb8; 0x51; 0x25; 0x63; 0xfc; 0xc2; 0xca; 0xb9; 0xf3;
                           (* MOV (% rax) (Imm64 (word 17562291160714782033)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x48; 0xb8; 0x84; 0x9e; 0x17; 0xa7; 0xad; 0xfa; 0xe6; 0xbc;
                           (* MOV (% rax) (Imm64 (word 13611842547513532036)) *)
  0x48; 0x19; 0xc1;        (* SBB (% rcx) (% rax) *)
  0x48; 0x83; 0xda; 0xff;  (* SBB (% rdx) (Imm8 (word 255)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x19; 0xc5;        (* SBB (% rbp) (% rax) *)
  0x4c; 0x0f; 0x43; 0xc3;  (* CMOVAE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x43; 0xc9;  (* CMOVAE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x43; 0xd2;  (* CMOVAE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x43; 0xdd;  (* CMOVAE (% r11) (% rbp) *)
  0x48; 0xb8; 0xa8; 0x92; 0x31; 0x7e; 0x61; 0xe5; 0xdc; 0x79;
                           (* MOV (% rax) (Imm64 (word 8781145580357391016)) *)
  0x4c; 0x29; 0xc0;        (* SUB (% rax) (% r8) *)
  0x48; 0xb8; 0x42; 0xcf; 0x8b; 0xd3; 0x56; 0x7d; 0x73; 0xde;
                           (* MOV (% rax) (Imm64 (word 16029293310611541826)) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0x7f;
                           (* MOV (% rax) (Imm64 (word 9223372036854775807)) *)
  0x4c; 0x19; 0xd0;        (* SBB (% rax) (% r10) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x80; 0xff; 0xff; 0xff; 0x7f;
                           (* MOV (% rax) (Imm64 (word 9223372034707292160)) *)
  0x4c; 0x19; 0xd8;        (* SBB (% rax) (% r11) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% rax) *)
  0x48; 0xbb; 0x51; 0x25; 0x63; 0xfc; 0xc2; 0xca; 0xb9; 0xf3;
                           (* MOV (% rbx) (Imm64 (word 17562291160714782033)) *)
  0x4c; 0x29; 0xc3;        (* SUB (% rbx) (% r8) *)
  0x48; 0xb9; 0x84; 0x9e; 0x17; 0xa7; 0xad; 0xfa; 0xe6; 0xbc;
                           (* MOV (% rcx) (Imm64 (word 13611842547513532036)) *)
  0x4c; 0x19; 0xc9;        (* SBB (% rcx) (% r9) *)
  0x48; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xd2;        (* SBB (% rdx) (% r10) *)
  0x48; 0xbd; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x19; 0xdd;        (* SBB (% rbp) (% r11) *)
  0x48; 0x85; 0xc0;        (* TEST (% rax) (% rax) *)
  0x4c; 0x0f; 0x45; 0xc3;  (* CMOVNE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x45; 0xc9;  (* CMOVNE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x45; 0xd2;  (* CMOVNE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x45; 0xdd;  (* CMOVNE (% r11) (% rbp) *)
  0x44; 0x89; 0xc0;        (* MOV (% eax) (% r8d) *)
  0xf7; 0xd0;              (* NOT (% eax) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% rax) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x49; 0xd1; 0xeb;        (* SHR (% r11) (Imm8 (word 1)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x80;
                           (* MOV (% rax) (Imm64 (word 9223372036854775808)) *)
  0x49; 0x09; 0xc3;        (* OR (% r11) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r11) *)
  0x48; 0xc7; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (Imm32 (word 0)) *)
  0x4c; 0x8d; 0x25]); ADDR ("WHOLE_READONLY_data",(-4)); b[
                           (* LEA (% r12) (Riprel (word_sx (iword (&WHOLE_READONLY_data - (&pc + &347))))) *)
  0x48; 0x8b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x8b; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x23;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 35)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x07;        (* SHL (% edx) (Imm8 (word 7)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x07;  (* SHR (% r9d) (Imm8 (word 7)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x7f;        (* AND (% ecx) (Imm8 (word 127)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0xd5; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13781)) *)
  0x48; 0xc7; 0x44; 0x24; 0x40; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,64))) (Imm32 (word 1)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rax) *)
  0x48; 0xc7; 0x44; 0x24; 0x50; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (Memop Quadword (%% (rsp,80))) (Imm32 (word 4294967295)) *)
  0xb8; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967294)) *)
  0x48; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x8b; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x07;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 7)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x20; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,8192)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x0c; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13580)) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x8b; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x2b;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 43)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x30; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,12288)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xcd; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9677)) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x8b; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x0f;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 15)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x40; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,16384)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x27; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9511)) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x8b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x33;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 51)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x50; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,20480)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x81; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9345)) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x8b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x17;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 23)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x60; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,24576)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xdb; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9179)) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x8b; 0x94; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x3b;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 59)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x70; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,28672)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x35; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9013)) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x8b; 0x94; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x1f;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 31)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x80; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,32768)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x8f; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8847)) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x8b; 0x94; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x03;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 3)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x90; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,36864)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xe9; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8681)) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xce; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8654)) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x01; 0xc0;        (* ADD (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rax) *)
  0x49; 0xc7; 0xc5; 0x03; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Imm32 (word 3)) *)
  0x48; 0x8b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x8b; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x23;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 35)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x07;        (* SHL (% edx) (Imm8 (word 7)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x07;  (* SHR (% r9d) (Imm8 (word 7)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x7f;        (* AND (% ecx) (Imm8 (word 127)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x0e; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2062)) *)
  0x48; 0x8b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x8b; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x07;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 7)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x20; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,8192)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x12; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8210)) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x8b; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x2b;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 43)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x30; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,12288)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x6c; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8044)) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x8b; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x0f;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 15)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x40; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,16384)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xc6; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7878)) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x8b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x33;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 51)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x50; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,20480)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x20; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7712)) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x8b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x17;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 23)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x60; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,24576)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x7a; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7546)) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x8b; 0x94; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x3b;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 59)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x70; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,28672)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xd4; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7380)) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x8b; 0x94; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x1f;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 31)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x80; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,32768)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x2e; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7214)) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x8b; 0x94; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x03;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 3)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x04;  (* SHR (% rdx) (Imm8 (word 4)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x08;  (* SHR (% rdx) (Imm8 (word 8)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0c;  (* SHR (% rdx) (Imm8 (word 12)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x10;  (* SHR (% rdx) (Imm8 (word 16)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x14;  (* SHR (% rdx) (Imm8 (word 20)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x18;  (* SHR (% rdx) (Imm8 (word 24)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x90; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,36864)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x88; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7048)) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x6d; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7021)) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x01; 0xc0;        (* ADD (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rax) *)
  0x49; 0x83; 0xed; 0x01;  (* SUB (% r13) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x9c; 0xf9; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294965660)) *)
  0x49; 0x8b; 0x84; 0x24; 0x00; 0xa0; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,40960))) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x08; 0xa0; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,40968))) *)
  0x48; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x10; 0xa0; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,40976))) *)
  0x48; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x18; 0xa0; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,40984))) *)
  0x48; 0x89; 0x44; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x20; 0xa0; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,40992))) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x28; 0xa0; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,41000))) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x30; 0xa0; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,41008))) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x38; 0xa0; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,41016))) *)
  0x48; 0x89; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rax) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x71; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6769)) *)
  0x48; 0x8b; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,304))) *)
  0x48; 0x85; 0xc0;        (* TEST (% rax) (% rax) *)
  0x48; 0x8b; 0x0c; 0x24;  (* MOV (% rcx) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x0f; 0x45; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* CMOVNE (% rcx) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x0f; 0x45; 0x94; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* CMOVNE (% rdx) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x89; 0x54; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rdx) *)
  0x4c; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x0f; 0x45; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* CMOVNE (% r8) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r8) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x0f; 0x45; 0x8c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* CMOVNE (% r9) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x89; 0x4c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r9) *)
  0x4c; 0x8b; 0x54; 0x24; 0x20;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x0f; 0x45; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* CMOVNE (% r10) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x89; 0x54; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r10) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x28;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x0f; 0x45; 0x9c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* CMOVNE (% r11) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x89; 0x5c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r11) *)
  0x48; 0x8b; 0x4c; 0x24; 0x30;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x0f; 0x45; 0x8c; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* CMOVNE (% rcx) (Memop Quadword (%% (rsp,208))) *)
  0x48; 0x89; 0x4c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rcx) *)
  0x48; 0x8b; 0x54; 0x24; 0x38;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x0f; 0x45; 0x94; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* CMOVNE (% rdx) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x89; 0x54; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdx) *)
  0x4c; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x0f; 0x45; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* CMOVNE (% r8) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r8) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x0f; 0x45; 0x8c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* CMOVNE (% r9) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r9) *)
  0x4c; 0x8b; 0x54; 0x24; 0x50;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x0f; 0x45; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* CMOVNE (% r10) (Memop Quadword (%% (rsp,240))) *)
  0x4c; 0x89; 0x54; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r10) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x58;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x0f; 0x45; 0x9c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* CMOVNE (% r11) (Memop Quadword (%% (rsp,248))) *)
  0x4c; 0x89; 0x5c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r11) *)
  0x4c; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x28;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x30;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x38;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x09; 0xc8;        (* OR (% rax) (% r9) *)
  0x4c; 0x09; 0xd0;        (* OR (% rax) (% r10) *)
  0x4c; 0x09; 0xd8;        (* OR (% rax) (% r11) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x23; 0x84; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* AND (% rax) (Memop Quadword (%% (rsp,312))) *)
  0x48; 0xc7; 0xc3; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbx) (Imm32 (word 4294967295)) *)
  0x48; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm64 (word 4294967295)) *)
  0x31; 0xd2;              (* XOR (% edx) (% edx) *)
  0x48; 0xbd; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x29; 0xc3;        (* SUB (% rbx) (% r8) *)
  0x4c; 0x19; 0xc9;        (* SBB (% rcx) (% r9) *)
  0x4c; 0x19; 0xd2;        (* SBB (% rdx) (% r10) *)
  0x4c; 0x19; 0xdd;        (* SBB (% rbp) (% r11) *)
  0x48; 0x85; 0xc0;        (* TEST (% rax) (% rax) *)
  0x4c; 0x0f; 0x45; 0xc3;  (* CMOVNE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x45; 0xc9;  (* CMOVNE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x45; 0xd2;  (* CMOVNE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x45; 0xdd;  (* CMOVNE (% r11) (% rbp) *)
  0x48; 0x8b; 0xbc; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rax) *)
  0x4c; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r9) *)
  0x4c; 0x89; 0x57; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r11) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x89; 0x47; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x89; 0x47; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x48; 0x89; 0x47; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x48; 0x89; 0x47; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% rax) *)
  0x48; 0x81; 0xc4; 0x40; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 320)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xc3;                    (* RET *)
  0x48; 0x83; 0xec; 0x20;  (* SUB (% rsp) (Imm8 (word 32)) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x48; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rdx) *)
  0xc4; 0x41; 0x79; 0x6e; 0xf8;
                           (* VMOVD (%_% xmm15) (% r8d) *)
  0xc4; 0x42; 0x7d; 0x79; 0xff;
                           (* VPBROADCASTW (%_% ymm15) (%_% xmm15) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0xc5; 0x79; 0x6e; 0xe8;  (* VMOVD (%_% xmm13) (% eax) *)
  0xc4; 0x42; 0x7d; 0x79; 0xed;
                           (* VPBROADCASTW (%_% ymm13) (%_% xmm13) *)
  0xc4; 0x41; 0x7d; 0x6f; 0xf5;
                           (* VMOVDQA (%_% ymm14) (%_% ymm13) *)
  0xc5; 0xfd; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm0) *)
  0xc5; 0xf5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm1) *)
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
  0x48; 0x89; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rsi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x40;  (* LEA (% rsi) (%% (rsi,64)) *)
  0xe8; 0xa5; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 15013)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x18;  (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,0))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x20;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,32))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x40;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,64))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x60;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,96))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,128))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,160))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,192))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,224))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,288))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,320))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,352))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,416))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,448))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,480))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,512))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,544))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,576))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,608))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,640))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,672))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,704))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,736))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,768))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,800))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,832))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,864))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,896))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,928))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,960))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,992))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x76; 0x20;  (* LEA (% rsi) (%% (rsi,32)) *)
  0xe8; 0x54; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14420)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1024))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1056))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1088))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1120))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1152))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1184))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1216))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1248))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1280))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1312))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1344))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1376))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1408))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1440))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1472))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1504))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1536))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1568))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1600))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1632))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1664))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1696))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1728))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1760))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1792))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1824))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1856))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1888))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1920))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1952))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1984))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2016))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x2b; 0x04; 0x24;  (* SUB (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x1b; 0x4c; 0x24; 0x08;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x10;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x18;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r9) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x03; 0x04; 0x24;  (* ADD (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x13; 0x4c; 0x24; 0x08;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x13; 0x44; 0x24; 0x10;
                           (* ADC (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x18;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x29; 0xd8;        (* SUB (% rax) (% r11) *)
  0x48; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rax) *)
  0x4c; 0x19; 0xd1;        (* SBB (% rcx) (% r10) *)
  0x48; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rcx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r8) *)
  0x49; 0x19; 0xd1;        (* SBB (% r9) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r9) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0xe8; 0x04; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13060)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2048))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2080))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2112))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2144))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2176))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2208))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2240))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2272))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2304))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2336))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2368))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2400))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2432))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2464))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2496))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2528))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2560))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2592))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2624))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2656))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2688))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2720))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2752))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2784))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2816))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2848))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2880))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2912))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2944))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2976))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3008))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3040))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x4d; 0x31; 0xdb;        (* XOR (% r11) (% r11) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x03; 0x46; 0x40;  (* ADD (% rax) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x8b; 0x4e; 0x28;  (* MOV (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x13; 0x4e; 0x48;  (* ADC (% rcx) (Memop Quadword (%% (rsi,72))) *)
  0x4c; 0x8b; 0x46; 0x30;  (* MOV (% r8) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x13; 0x46; 0x50;  (* ADC (% r8) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x8b; 0x4e; 0x38;  (* MOV (% r9) (Memop Quadword (%% (rsi,56))) *)
  0x4c; 0x13; 0x4e; 0x58;  (* ADC (% r9) (Memop Quadword (%% (rsi,88))) *)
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
  0x48; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r9) *)
  0x48; 0x8d; 0x54; 0x24; 0x20;
                           (* LEA (% rdx) (%% (rsp,32)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x36;        (* LEA (% rsi) (%% (rsi,0)) *)
  0xe8; 0x30; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12336)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3072))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3104))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3136))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3168))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3200))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3232))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3264))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3296))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3328))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3360))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3392))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3424))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3456))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3488))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3520))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3552))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3584))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3616))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3648))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3680))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3712))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3744))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3776))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3808))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3840))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3872))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3904))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3936))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3968))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4000))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4032))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4064))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x10; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12304)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4096))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4128))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4160))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4192))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4224))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4256))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4288))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4320))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4352))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4384))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4416))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4448))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4480))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4512))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4544))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4576))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4608))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4640))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4672))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4704))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4736))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4768))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4800))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4832))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4864))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4896))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4928))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4960))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4992))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5024))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5056))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5088))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0xe8; 0xb1; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11697)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5120))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5152))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5184))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5216))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5248))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5280))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5312))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5344))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5376))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5408))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5440))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5472))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5504))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5536))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5568))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5600))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5632))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5664))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5696))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5728))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5760))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5792))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5824))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5856))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5888))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5920))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5952))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5984))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6016))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6048))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6080))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6112))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x49; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm32 (word 4294967295)) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x4c; 0x2b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,160))) *)
  0x49; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Imm64 (word 4294967295)) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,176))) *)
  0x49; 0xbb; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,184))) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0xc7; 0xc2; 0x09; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 9)) *)
  0xc4; 0xc2; 0xbb; 0xf6; 0xc0;
                           (* MULX4 (% rax,% r8) (% rdx,% r8) *)
  0xc4; 0xc2; 0xb3; 0xf6; 0xc9;
                           (* MULX4 (% rcx,% r9) (% rdx,% r9) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0xc4; 0xc2; 0xab; 0xf6; 0xc2;
                           (* MULX4 (% rax,% r10) (% rdx,% r10) *)
  0x49; 0x11; 0xca;        (* ADC (% r10) (% rcx) *)
  0xc4; 0xc2; 0xa3; 0xf6; 0xcb;
                           (* MULX4 (% rcx,% r11) (% rdx,% r11) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x11; 0xcc;        (* ADC (% r12) (% rcx) *)
  0x48; 0xc7; 0xc2; 0x0c; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 12)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsp,128))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsp,136))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsp,144))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd9;
                           (* ADOX (% r11) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MULX4 (% rdx,% rax) (% rdx,Memop Quadword (%% (rsp,152))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x49; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADOX (% rdx) (% r12) *)
  0x48; 0x83; 0xd2; 0x01;  (* ADC (% rdx) (Imm8 (word 1)) *)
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
  0x4c; 0x89; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r8) *)
  0x49; 0x11; 0xc1;        (* ADC (% r9) (% rax) *)
  0x4c; 0x89; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r9) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r10) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r11) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x2b; 0x04; 0x24;  (* SUB (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x1b; 0x4c; 0x24; 0x08;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x10;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x58;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x18;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r9) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0xe8; 0xba; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10682)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6144))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6176))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6208))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6240))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6272))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6304))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6336))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6368))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6400))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6432))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6464))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6496))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6528))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6560))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6592))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6624))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6656))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6688))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6720))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6752))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6784))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6816))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6848))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6880))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6912))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6944))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6976))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7008))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7040))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7072))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7104))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7136))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0xe8; 0x11; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9489)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7168))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7200))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7232))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7264))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7296))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7328))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7360))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7392))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7424))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7456))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7488))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7520))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7552))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7584))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7616))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7648))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7680))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7712))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7744))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7776))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7808))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7840))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7872))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7904))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7936))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7968))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8000))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8032))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8064))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8096))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8128))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8160))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x2b; 0x44; 0x24; 0x20;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x1b; 0x4c; 0x24; 0x28;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x30;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x58;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x38;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,56))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x47; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4f; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x47; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4f; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% r9) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x8b; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4d; 0x0f; 0xa4; 0xd3; 0x02;
                           (* SHLD (% r11) (% r10) (Imm8 (word 2)) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x02;
                           (* SHLD (% r10) (% r9) (Imm8 (word 2)) *)
  0x4c; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x02;
                           (* SHLD (% r9) (% r8) (Imm8 (word 2)) *)
  0x49; 0xc1; 0xe0; 0x02;  (* SHL (% r8) (Imm8 (word 2)) *)
  0x48; 0xc1; 0xea; 0x3e;  (* SHR (% rdx) (Imm8 (word 62)) *)
  0x48; 0x83; 0xc2; 0x01;  (* ADD (% rdx) (Imm8 (word 1)) *)
  0x4c; 0x2b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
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
  0x49; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm32 (word 4294967295)) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x4c; 0x2b; 0x04; 0x24;  (* SUB (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x49; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Imm64 (word 4294967295)) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x08;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x1b; 0x54; 0x24; 0x10;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0xbb; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x18;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x4d; 0x89; 0xdc;        (* MOV (% r12) (% r11) *)
  0x4d; 0x0f; 0xa4; 0xd3; 0x03;
                           (* SHLD (% r11) (% r10) (Imm8 (word 3)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x03;
                           (* SHLD (% r10) (% r9) (Imm8 (word 3)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x03;
                           (* SHLD (% r9) (% r8) (Imm8 (word 3)) *)
  0x49; 0xc1; 0xe0; 0x03;  (* SHL (% r8) (Imm8 (word 3)) *)
  0x49; 0xc1; 0xec; 0x3d;  (* SHR (% r12) (Imm8 (word 61)) *)
  0x48; 0xc7; 0xc2; 0x03; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 3)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4c; 0x24; 0x60;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsp,96))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4c; 0x24; 0x68;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsp,104))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4c; 0x24; 0x70;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsp,112))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd9;
                           (* ADOX (% r11) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x54; 0x24; 0x78;
                           (* MULX4 (% rdx,% rax) (% rdx,Memop Quadword (%% (rsp,120))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x49; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADOX (% rdx) (% r12) *)
  0x48; 0x83; 0xd2; 0x01;  (* ADC (% rdx) (Imm8 (word 1)) *)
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
  0x4c; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r8) *)
  0x49; 0x11; 0xc1;        (* ADC (% r9) (% rax) *)
  0x4c; 0x89; 0x4f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r9) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r10) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x4c; 0x89; 0x5f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r11) *)
  0x48; 0x81; 0xc4; 0xd0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 208)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0x48; 0x8b; 0x74; 0x24; 0x10;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,16))) *)
  0xc5; 0xfe; 0x7f; 0x06;  (* VMOVDQU (Memop Word256 (%% (rsi,0))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x4e; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rsi,32))) (%_% ymm1) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x4c; 0x8b; 0x5c; 0x24; 0x08;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x2b; 0x46; 0x20;  (* SUB (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm64 (word 4294967295)) *)
  0x48; 0x1b; 0x4e; 0x28;  (* SBB (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0xba; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 0)) *)
  0x48; 0x1b; 0x56; 0x30;  (* SBB (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0x49; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x1b; 0x46; 0x38;  (* SBB (% r8) (Memop Quadword (%% (rsi,56))) *)
  0x4d; 0x85; 0xdb;        (* TEST (% r11) (% r11) *)
  0x48; 0x0f; 0x44; 0x46; 0x20;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x0f; 0x44; 0x4e; 0x28;
                           (* CMOVE (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x0f; 0x44; 0x56; 0x30;
                           (* CMOVE (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x0f; 0x44; 0x46; 0x38;
                           (* CMOVE (% r8) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x89; 0x46; 0x20;  (* MOV (Memop Quadword (%% (rsi,32))) (% rax) *)
  0x48; 0x89; 0x4e; 0x28;  (* MOV (Memop Quadword (%% (rsi,40))) (% rcx) *)
  0x48; 0x89; 0x56; 0x30;  (* MOV (Memop Quadword (%% (rsi,48))) (% rdx) *)
  0x4c; 0x89; 0x46; 0x38;  (* MOV (Memop Quadword (%% (rsi,56))) (% r8) *)
  0x48; 0x83; 0xc4; 0x20;  (* ADD (% rsp) (Imm8 (word 32)) *)
  0xc3;                    (* RET *)
  0x48; 0x83; 0xec; 0x20;  (* SUB (% rsp) (Imm8 (word 32)) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x48; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rdx) *)
  0xc4; 0x41; 0x79; 0x6e; 0xf8;
                           (* VMOVD (%_% xmm15) (% r8d) *)
  0xc4; 0x42; 0x7d; 0x79; 0xff;
                           (* VPBROADCASTW (%_% ymm15) (%_% xmm15) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0xc5; 0x79; 0x6e; 0xe8;  (* VMOVD (%_% xmm13) (% eax) *)
  0xc4; 0x42; 0x7d; 0x79; 0xed;
                           (* VPBROADCASTW (%_% ymm13) (%_% xmm13) *)
  0xc4; 0x41; 0x7d; 0x6f; 0xf5;
                           (* VMOVDQA (%_% ymm14) (%_% ymm13) *)
  0xc5; 0xfd; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm0) *)
  0xc5; 0xf5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm1) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xd0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 208)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0x89; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rdi) *)
  0x48; 0x89; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rsi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x40;  (* LEA (% rsi) (%% (rsi,64)) *)
  0xe8; 0xf8; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8696)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x18;  (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,0))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x20;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,32))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x40;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,64))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x60;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,96))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,128))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,160))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,192))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,224))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,288))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,320))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,352))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,416))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,448))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,480))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x55; 0x20;  (* LEA (% rdx) (%% (rbp,32)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x76; 0x40;  (* LEA (% rsi) (%% (rsi,64)) *)
  0xe8; 0x81; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7809)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,512))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,544))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,576))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,608))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,640))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,672))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,704))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,736))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,768))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,800))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,832))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,864))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,896))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,928))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,960))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,992))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (rbp,0)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x3f; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7487)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1024))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1056))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1088))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1120))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1152))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1184))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1216))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1248))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1280))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1312))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1344))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1376))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1408))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1440))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1472))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1504))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x54; 0x24; 0x20;
                           (* LEA (% rdx) (%% (rsp,32)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xfc; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7164)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1536))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1568))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1600))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1632))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1664))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1696))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1728))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1760))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1792))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1824))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1856))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1888))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1920))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1952))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1984))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2016))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x2b; 0x06;        (* SUB (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x1b; 0x4e; 0x08;  (* SBB (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x1b; 0x46; 0x10;  (* SBB (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x58;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x1b; 0x4e; 0x18;  (* SBB (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r9) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x2b; 0x46; 0x20;  (* SUB (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x28;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x1b; 0x4e; 0x28;  (* SBB (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x1b; 0x46; 0x30;  (* SBB (% r8) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x38;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x1b; 0x4e; 0x38;  (* SBB (% r9) (Memop Quadword (%% (rsi,56))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r9) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0xe8; 0x43; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7235)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2048))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2080))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2112))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2144))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2176))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2208))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2240))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2272))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2304))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2336))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2368))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2400))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2432))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2464))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2496))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2528))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0xe8; 0x05; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6917)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2560))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2592))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2624))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2656))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2688))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2720))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2752))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2784))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2816))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2848))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2880))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2912))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2944))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2976))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3008))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3040))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x16;        (* LEA (% rdx) (%% (rsi,0)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x7e; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6014)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3072))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3104))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3136))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3168))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3200))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3232))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3264))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3296))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xca; 0x16; 0x00; 0x00;
                           (* CALL (Imm32 (word 5834)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3328))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3360))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3392))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3424))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3456))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3488))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3520))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3552))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x2b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x08;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x1b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x1b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,152))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r9) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x2b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,72))) *)
  0x48; 0x1b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x1b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x58;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,152))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r9) *)
  0x48; 0x8d; 0x56; 0x40;  (* LEA (% rdx) (%% (rsi,64)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0xe8; 0x45; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5445)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3584))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3616))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3648))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3680))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3712))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3744))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3776))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3808))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x2b; 0x44; 0x24; 0x40;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x08;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x1b; 0x4c; 0x24; 0x48;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x50;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x58;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r9) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x2b; 0x04; 0x24;  (* SUB (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x1b; 0x4c; 0x24; 0x08;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x10;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x18;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r9) *)
  0x48; 0x8d; 0x56; 0x20;  (* LEA (% rdx) (%% (rsi,32)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xc7; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 5063)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3840))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3872))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3904))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3936))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3968))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4000))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4032))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4064))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0xe8; 0x0d; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 4877)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x2b; 0x44; 0x24; 0x60;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x1b; 0x4c; 0x24; 0x68;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x70;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x78;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,120))) *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10d) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x31; 0xd2;        (* XOR (% rdx) (% rdx) *)
  0x4d; 0x21; 0xda;        (* AND (% r10) (% r11) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rax) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rcx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r8) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r9) *)
  0x4c; 0x8b; 0x04; 0x24;  (* MOV (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x08;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x10;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x4c; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r9) *)
  0x4c; 0x89; 0x57; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r11) *)
  0x4c; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x89; 0x47; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% r9) *)
  0x4c; 0x89; 0x57; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% r11) *)
  0x48; 0x81; 0xc4; 0xd0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 208)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0x48; 0x8b; 0x74; 0x24; 0x10;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,16))) *)
  0xc5; 0xfe; 0x7f; 0x06;  (* VMOVDQU (Memop Word256 (%% (rsi,0))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x4e; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rsi,32))) (%_% ymm1) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x4c; 0x8b; 0x5c; 0x24; 0x08;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x2b; 0x46; 0x20;  (* SUB (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm64 (word 4294967295)) *)
  0x48; 0x1b; 0x4e; 0x28;  (* SBB (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0xba; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 0)) *)
  0x48; 0x1b; 0x56; 0x30;  (* SBB (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0x49; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x1b; 0x46; 0x38;  (* SBB (% r8) (Memop Quadword (%% (rsi,56))) *)
  0x4d; 0x85; 0xdb;        (* TEST (% r11) (% r11) *)
  0x48; 0x0f; 0x44; 0x46; 0x20;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x0f; 0x44; 0x4e; 0x28;
                           (* CMOVE (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x0f; 0x44; 0x56; 0x30;
                           (* CMOVE (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x0f; 0x44; 0x46; 0x38;
                           (* CMOVE (% r8) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x89; 0x46; 0x20;  (* MOV (Memop Quadword (%% (rsi,32))) (% rax) *)
  0x48; 0x89; 0x4e; 0x28;  (* MOV (Memop Quadword (%% (rsi,40))) (% rcx) *)
  0x48; 0x89; 0x56; 0x30;  (* MOV (Memop Quadword (%% (rsi,48))) (% rdx) *)
  0x4c; 0x89; 0x46; 0x38;  (* MOV (Memop Quadword (%% (rsi,56))) (% r8) *)
  0x48; 0x83; 0xc4; 0x20;  (* ADD (% rsp) (Imm8 (word 32)) *)
  0xc3;                    (* RET *)
  0xc4; 0x41; 0x79; 0x6e; 0xf8;
                           (* VMOVD (%_% xmm15) (% r8d) *)
  0xc4; 0x42; 0x7d; 0x79; 0xff;
                           (* VPBROADCASTW (%_% ymm15) (%_% xmm15) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0xc5; 0x79; 0x6e; 0xe8;  (* VMOVD (%_% xmm13) (% eax) *)
  0xc4; 0x42; 0x7d; 0x79; 0xed;
                           (* VPBROADCASTW (%_% ymm13) (%_% xmm13) *)
  0xc4; 0x41; 0x7d; 0x6f; 0xf5;
                           (* VMOVDQA (%_% ymm14) (%_% ymm13) *)
  0xc5; 0xfd; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm0) *)
  0xc5; 0xf5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm1) *)
  0x48; 0x89; 0xc8;        (* MOV (% rax) (% rcx) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x18;  (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,0))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x20;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,32))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x40;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,64))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x60;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,96))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,128))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,160))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,192))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,224))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,288))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,320))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,352))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,416))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,448))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,480))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,512))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,544))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,576))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,608))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,640))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,672))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,704))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,736))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,768))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,800))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,832))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,864))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,896))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,928))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,960))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,992))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1024))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1056))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1088))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1120))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1152))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1184))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1216))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1248))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1280))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1312))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1344))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1376))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1408))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1440))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1472))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1504))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1536))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1568))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1600))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1632))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1664))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1696))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1728))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1760))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1792))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1824))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1856))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1888))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1920))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1952))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1984))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2016))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2048))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2080))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2112))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2144))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2176))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2208))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2240))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2272))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2304))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2336))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2368))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2400))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2432))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2464))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2496))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2528))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2560))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2592))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2624))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2656))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2688))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2720))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2752))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2784))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2816))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2848))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2880))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2912))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2944))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2976))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3008))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3040))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3072))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3104))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3136))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3168))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3200))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3232))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3264))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3296))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3328))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3360))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3392))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3424))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3456))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3488))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3520))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3552))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3584))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3616))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3648))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3680))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3712))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3744))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3776))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3808))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3840))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3872))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3904))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3936))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3968))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4000))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4032))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4064))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4096))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4128))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4160))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4192))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4224))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4256))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4288))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4320))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4352))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4384))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4416))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4448))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4480))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4512))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4544))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4576))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4608))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4640))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4672))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4704))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4736))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4768))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4800))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4832))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4864))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4896))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4928))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4960))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4992))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5024))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5056))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5088))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5120))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5152))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5184))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5216))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5248))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5280))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5312))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5344))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5376))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5408))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5440))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5472))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5504))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5536))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5568))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5600))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5632))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5664))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5696))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5728))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5760))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5792))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5824))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5856))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5888))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5920))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5952))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5984))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6016))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6048))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6080))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6112))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6144))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6176))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6208))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6240))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6272))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6304))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6336))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x18; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6368))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6400))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6432))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6464))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6496))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6528))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6560))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6592))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x19; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6624))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6656))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6688))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6720))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6752))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6784))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6816))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6848))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6880))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6912))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6944))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6976))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7008))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7040))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7072))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7104))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7136))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7168))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7200))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7232))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7264))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7296))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7328))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7360))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7392))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7424))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7456))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7488))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7520))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7552))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7584))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7616))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7648))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7680))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7712))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7744))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7776))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7808))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7840))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7872))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7904))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7936))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,7968))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8000))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8032))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8064))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8096))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8128))) *)
  0xc5; 0xa5; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm11) (%_% ymm0) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x1f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,8160))) *)
  0xc5; 0xa5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm11) (%_% ymm1) *)
  0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
  0xc5; 0xfe; 0x7f; 0x06;  (* VMOVDQU (Memop Word256 (%% (rsi,0))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x4e; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rsi,32))) (%_% ymm1) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x4d; 0x89; 0xcb;        (* MOV (% r11) (% r9) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x2b; 0x46; 0x20;  (* SUB (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm64 (word 4294967295)) *)
  0x48; 0x1b; 0x4e; 0x28;  (* SBB (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0xba; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 0)) *)
  0x48; 0x1b; 0x56; 0x30;  (* SBB (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0x49; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x1b; 0x46; 0x38;  (* SBB (% r8) (Memop Quadword (%% (rsi,56))) *)
  0x4d; 0x85; 0xdb;        (* TEST (% r11) (% r11) *)
  0x48; 0x0f; 0x44; 0x46; 0x20;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x0f; 0x44; 0x4e; 0x28;
                           (* CMOVE (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x0f; 0x44; 0x56; 0x30;
                           (* CMOVE (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x0f; 0x44; 0x46; 0x38;
                           (* CMOVE (% r8) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x89; 0x46; 0x20;  (* MOV (Memop Quadword (%% (rsi,32))) (% rax) *)
  0x48; 0x89; 0x4e; 0x28;  (* MOV (Memop Quadword (%% (rsi,40))) (% rcx) *)
  0x48; 0x89; 0x56; 0x30;  (* MOV (Memop Quadword (%% (rsi,48))) (% rdx) *)
  0x4c; 0x89; 0x46; 0x38;  (* MOV (Memop Quadword (%% (rsi,56))) (% r8) *)
  0xc3;                    (* RET *)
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
  0xc3                     (* RET *)
]];;

let p256_montjscalarmulbase_mc,
    (p256_montjscalarmulbase_table_data::_) =
  define_assert_relocs_from_elf "p256_montjscalarmulbase_mc"
    "x86/p256/p256_montjscalarmulbase.o"
    (fun b ADDR -> p256_montjscalarmulbase_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p256_montjscalarmulbase_tmc =
  define_trimmed "p256_montjscalarmulbase_tmc"
    p256_montjscalarmulbase_mc;;

let P256_MONTJSCALARMULBASE_EXEC =
  X86_MK_EXEC_RULE p256_montjscalarmulbase_tmc;;

(* ------------------------------------------------------------------------- *)
(* The precomputed table (see P256_CB_TABLE_TAC).                            *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p256_montjscalarmulbase_table_data <=>
   read (memory :> bytes(tab,41024)) s =
   num_of_bytelist p256_montjscalarmulbase_table_data`,
  P256_CB_BYTES_LOADED_TAC p256_montjscalarmulbase_table_data);;

let P256_MONTJSCALARMULBASE_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,41024)) s =
   num_of_bytelist p256_montjscalarmulbase_table_data
   ==> (!idx. idx < 128
              ==> represents2_p256
                   (group_zpow p256_group G_256 (p256_hmb_entry 8 idx))
                   (bignum_from_memory (word_add wpc (word(64 * idx)),4) s,
                    bignum_from_memory
                     (word_add wpc (word(64 * idx + 32)),4) s) /\
                  ~(bignum_from_memory
                     (word_add wpc (word(64 * idx + 32)),4) s = 0)) /\
       (!m. m < 8
            ==> !idx. idx < 64
                ==> represents2_p256
                     (group_zpow p256_group G_256 (p256_hmb_entry m idx))
                     (bignum_from_memory
                       (word_add wpc
                         (word(8192 + 4096 * (7 - m) + 64 * idx)),4) s,
                      bignum_from_memory
                       (word_add wpc
                         (word(8192 + 4096 * (7 - m) + 64 * idx + 32)),4) s) /\
                    ~(bignum_from_memory
                       (word_add wpc
                         (word(8192 + 4096 * (7 - m) + 64 * idx + 32)),4) s =
                      0)) /\
       represents2_p256 (group_inv p256_group G_256)
        (bignum_from_memory (word_add wpc (word 40960),4) s,
         bignum_from_memory (word_add wpc (word 40992),4) s)`,
  P256_CB_TABLE_TAC P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA
   p256_montjscalarmulbase_table_data);;

(* ------------------------------------------------------------------------- *)
(* The local routines, verified on the routines blob: the code from 0x1094   *)
(* of the object (0x1090 of the trimmed code) to the end, which has no       *)
(* relocations. The doubling (at offset 0) also scans the 128 entries of the *)
(* top block, the mixed addition (at 0x18aa) the 64 entries of a block, the  *)
(* selection (at 0x2743) 128 entries, with AVX2; the point operations call   *)
(* the local copies of bignum_montmul_p256 (at 0x38c8) and                   *)
(* bignum_montsqr_p256 (at 0x3b0a).                                          *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmulbase_routines_mc =
  let text,_,_ =
    load_elf_x86 (load_file "x86/p256/p256_montjscalarmulbase.o") in
  define_word_list "p256_montjscalarmulbase_routines_mc"
   (term_of_bytes (Bytes.sub text 0x1094 (0x4db4 - 0x1094)));;

let P256_MONTJSCALARMULBASE_ROUTINES_EXEC =
  X86_MK_EXEC_RULE p256_montjscalarmulbase_routines_mc;;

(* The inline field operations of the doubling (as in p256_montjdouble.ml)
   and of the mixed addition (as in p256_montjmixadd.ml), with the local
   variables of each. *)

let p256_cb_blob =
  (p256_montjscalarmulbase_routines_mc,
   P256_MONTJSCALARMULBASE_ROUTINES_EXEC);;

let p256_cb_msim =
  X86_MACRO_SIM_ABBREV_TAC p256_montjscalarmulbase_routines_mc;;

let p256_cb_macro tac =
  tac p256_cb_msim P256_MONTJSCALARMULBASE_ROUTINES_EXEC;;

let mjd_lvs =
 ["x_1",[`RSI`; `0`];
  "y_1",[`RSI`; `32`];
  "z_1",[`RSI`; `64`];
  "x_3",[`RDI`; `0`];
  "y_3",[`RDI`; `32`];
  "z_3",[`RDI`; `64`];
  "z2",[`RSP`; `0`];
  "y4",[`RSP`; `0`];
  "y2",[`RSP`; `32`];
  "t1",[`RSP`; `64`];
  "t2",[`RSP`; `96`];
  "x2p",[`RSP`; `96`];
  "dx2",[`RSP`; `96`];
  "xy2",[`RSP`; `128`];
  "x4p",[`RSP`; `160`];
  "d",[`RSP`; `160`]];;

let MJD_SUB_P256_TAC = p256_cb_macro P256_CB_SUB_P256_TAC mjd_lvs;;
let MJD_WEAKADD_P256_TAC = p256_cb_macro P256_CB_WEAKADD_P256_TAC mjd_lvs;;
let MJD_ADD_P256_TAC = p256_cb_macro P256_CB_ADD_P256_TAC mjd_lvs;;
let MJD_CMSUBC9_P256_TAC = p256_cb_macro P256_CB_CMSUBC9_P256_TAC mjd_lvs;;
let MJD_CMSUB41_P256_TAC = p256_cb_macro P256_CB_CMSUB41_P256_TAC mjd_lvs;;
let MJD_CMSUB38_P256_TAC = p256_cb_macro P256_CB_CMSUB38_P256_TAC mjd_lvs;;

let mjm_lvs =
 ["x_1",[`RSI`; `0`];
  "y_1",[`RSI`; `32`];
  "z_1",[`RSI`; `64`];
  "x_2",[`RBP`; `0`];
  "y_2",[`RBP`; `32`];
  "z_2",[`RBP`; `64`];
  "x_3",[`RDI`; `0`];
  "y_3",[`RDI`; `32`];
  "z_3",[`RDI`; `64`];
  "zp2",[`RSP`; `0`];
  "ww",[`RSP`; `0`];
  "resx",[`RSP`; `0`];
  "yd",[`RSP`; `32`];
  "y2a",[`RSP`; `32`];
  "x2a",[`RSP`; `64`];
  "zzx2",[`RSP`; `64`];
  "zz",[`RSP`; `96`];
  "t1",[`RSP`; `96`];
  "t2",[`RSP`; `128`];
  "zzx1",[`RSP`; `128`];
  "resy",[`RSP`; `128`];
  "xd",[`RSP`; `160`];
  "resz",[`RSP`; `160`]];;

let MJM_SUB_P256_TAC = p256_cb_macro P256_CB_MSUB_P256_TAC mjm_lvs;;
let MJM_COPY4_TAC = p256_cb_macro P256_CB_COPY4_TAC mjm_lvs;;

(* The calls of the local field Montgomery multiplication and squaring. *)

let MBL_MONTMUL_TAC =
  P256_CB_LOCAL_MUL_TAC p256_cb_blob 0x38c8
   (bignum_montmul_p256_tmc,
    BIGNUM_MONTMUL_P256_NOIBT_SUBROUTINE_CORRECT,
    BIGNUM_MONTMUL_P256_CORRECT,`[RBX; R12; R13; R14; R15]`,40);;

let MBL_MONTSQR_TAC =
  P256_CB_LOCAL_SQR_TAC p256_cb_blob 0x3b0a
   (bignum_montsqr_p256_tmc,
    BIGNUM_MONTSQR_P256_NOIBT_SUBROUTINE_CORRECT,
    BIGNUM_MONTSQR_P256_CORRECT,`[RBX; RBP; R12; R13; R14; R15]`,48);;

(* The scan groups (offset and length in the blob) of the doubling, with
   the window pointer at [rsp + 256], of the mixed addition, with the
   window pointer at [rsp + 256], and of the selection (no pointer load). *)

let MCB_JD_GROUP =
  P256_CB256_GROUPS P256_MONTJSCALARMULBASE_ROUTINES_EXEC
   [0x0075,131; 0x00f8,144; 0x0188,144; 0x0218,144; 0x02c6,144; 0x0356,144;
    0x03e6,144; 0x0476,144; 0x05d4,144; 0x0664,144; 0x06f4,144; 0x0784,144;
    0x08a8,144; 0x0938,144; 0x09c8,144; 0x0a58,144; 0x0b0a,144; 0x0b9a,144;
    0x0c2a,144; 0x0cba,144; 0x0d69,144; 0x0df9,144; 0x0e89,144; 0x0f19,144;
    0x1160,144; 0x11f0,144; 0x1280,144; 0x1310,144; 0x13c7,144; 0x1457,144;
    0x14e7,144; 0x1577,144] 256 128;;

let MCB_JM_GROUP =
  P256_CB256_GROUPS P256_MONTJSCALARMULBASE_ROUTINES_EXEC
   [0x1922,131; 0x19a5,144; 0x1a57,144; 0x1ae7,144; 0x1b99,144; 0x1c29,144;
    0x1cdc,144; 0x1d6c,144; 0x1ed7,144; 0x1f67,144; 0x2015,144; 0x20a5,144;
    0x215a,144; 0x220e,144; 0x2393,144; 0x2511,144] 256 64;;

let MCB_SEL_GROUP =
  P256_CB256_GROUPS P256_MONTJSCALARMULBASE_ROUTINES_EXEC
   [0x276b,123; 0x27e6,136; 0x286e,136; 0x28f6,136; 0x297e,136; 0x2a06,136;
    0x2a8e,136; 0x2b16,136; 0x2b9e,136; 0x2c26,136; 0x2cae,136; 0x2d36,136;
    0x2dbe,136; 0x2e46,136; 0x2ece,136; 0x2f56,136; 0x2fde,136; 0x3066,136;
    0x30ee,136; 0x3176,136; 0x31fe,136; 0x3286,136; 0x330e,136; 0x3396,136;
    0x341e,136; 0x34a6,136; 0x352e,136; 0x35b6,136; 0x363e,136; 0x36c6,136;
    0x374e,136; 0x37d6,136] (-1) 128;;

(* ------------------------------------------------------------------------- *)
(* Correctness of the local routines.                                        *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmulbase_jdouble_goal =
  p256_cb_jdouble_goal
   (lhs(concl p256_montjscalarmulbase_routines_mc)) 0 344;;

let p256_montjscalarmulbase_jmixadd_goal =
  p256_cb_jmixadd_goal
   (lhs(concl p256_montjscalarmulbase_routines_mc)) 0x18aa 344;;

let p256_montjscalarmulbase_select_goal =
  p256_cb_select_goal
   (lhs(concl p256_montjscalarmulbase_routines_mc)) 0x2743;;

(* The routines as lists of actions: steps, field operations (calls, with
   the result named, and inline macros), scan groups and the copies of the
   staged result. The doubling has 21 entry steps, then these actions; the
   24 steps of the store of the selected entry follow. *)

let mcb_jd_body =
 [P256cb_steps 3; P256cb_sqr("z2",0); P256cb_steps 2;
  P256cb_group MCB_JD_GROUP.(0); P256cb_group MCB_JD_GROUP.(1);
  P256cb_group MCB_JD_GROUP.(2); P256cb_group MCB_JD_GROUP.(3);
  P256cb_steps 3; P256cb_sqr("y2",32); P256cb_steps 2;
  P256cb_group MCB_JD_GROUP.(4); P256cb_group MCB_JD_GROUP.(5);
  P256cb_group MCB_JD_GROUP.(6); P256cb_group MCB_JD_GROUP.(7);
  P256cb_macro(MJD_SUB_P256_TAC,["t2";"x_1";"z2"]);
  P256cb_macro(MJD_WEAKADD_P256_TAC,["t1";"x_1";"z2"]); P256cb_steps 4;
  P256cb_mul("x2p",96); P256cb_steps 2; P256cb_group MCB_JD_GROUP.(8);
  P256cb_group MCB_JD_GROUP.(9); P256cb_group MCB_JD_GROUP.(10);
  P256cb_group MCB_JD_GROUP.(11);
  P256cb_macro(MJD_ADD_P256_TAC,["t1";"y_1";"z_1"]); P256cb_steps 4;
  P256cb_mul("xy2",128); P256cb_steps 2; P256cb_group MCB_JD_GROUP.(12);
  P256cb_group MCB_JD_GROUP.(13); P256cb_group MCB_JD_GROUP.(14);
  P256cb_group MCB_JD_GROUP.(15); P256cb_steps 3; P256cb_sqr("x4p",160);
  P256cb_steps 2; P256cb_group MCB_JD_GROUP.(16);
  P256cb_group MCB_JD_GROUP.(17); P256cb_group MCB_JD_GROUP.(18);
  P256cb_group MCB_JD_GROUP.(19); P256cb_steps 3; P256cb_sqr("t1",64);
  P256cb_steps 2; P256cb_group MCB_JD_GROUP.(20);
  P256cb_group MCB_JD_GROUP.(21); P256cb_group MCB_JD_GROUP.(22);
  P256cb_group MCB_JD_GROUP.(23);
  P256cb_macro(MJD_CMSUBC9_P256_TAC,["d";"xy2";"x4p"]);
  P256cb_macro(MJD_SUB_P256_TAC,["t1";"t1";"z2"]); P256cb_steps 3;
  P256cb_sqr("y4",0); P256cb_steps 2; P256cb_group MCB_JD_GROUP.(24);
  P256cb_group MCB_JD_GROUP.(25); P256cb_group MCB_JD_GROUP.(26);
  P256cb_group MCB_JD_GROUP.(27); P256cb_steps 4; P256cb_mul("dx2",96);
  P256cb_steps 2; P256cb_group MCB_JD_GROUP.(28);
  P256cb_group MCB_JD_GROUP.(29); P256cb_group MCB_JD_GROUP.(30);
  P256cb_group MCB_JD_GROUP.(31);
  P256cb_macro(MJD_SUB_P256_TAC,["z_3";"t1";"y2"]);
  P256cb_macro(MJD_CMSUB41_P256_TAC,["x_3";"xy2";"d"]);
  P256cb_macro(MJD_CMSUB38_P256_TAC,["y_3";"dx2";"y4"]); P256cb_steps 7];;

(* The mixed addition: 22 entry steps, these actions, 24 steps of the
   store. *)

let mcb_jm_body =
 [P256cb_steps 3; P256cb_sqr("zp2",0); P256cb_steps 2;
  P256cb_group MCB_JM_GROUP.(0); P256cb_group MCB_JM_GROUP.(1);
  P256cb_steps 4; P256cb_mul("y2a",32); P256cb_steps 2;
  P256cb_group MCB_JM_GROUP.(2); P256cb_group MCB_JM_GROUP.(3);
  P256cb_steps 4; P256cb_mul("x2a",64); P256cb_steps 2;
  P256cb_group MCB_JM_GROUP.(4); P256cb_group MCB_JM_GROUP.(5);
  P256cb_steps 4; P256cb_mul("y2a",32); P256cb_steps 2;
  P256cb_group MCB_JM_GROUP.(6); P256cb_group MCB_JM_GROUP.(7);
  P256cb_macro(MJM_SUB_P256_TAC,["xd";"x2a";"x_1"]);
  P256cb_macro(MJM_SUB_P256_TAC,["yd";"y2a";"y_1"]); P256cb_steps 3;
  P256cb_sqr("zz",96); P256cb_steps 2; P256cb_group MCB_JM_GROUP.(8);
  P256cb_group MCB_JM_GROUP.(9); P256cb_steps 3; P256cb_sqr("ww",0);
  P256cb_steps 2; P256cb_group MCB_JM_GROUP.(10);
  P256cb_group MCB_JM_GROUP.(11); P256cb_steps 4; P256cb_mul("zzx1",128);
  P256cb_steps 2; P256cb_group MCB_JM_GROUP.(12); P256cb_steps 4;
  P256cb_mul("zzx2",64); P256cb_steps 2; P256cb_group MCB_JM_GROUP.(13);
  P256cb_macro(MJM_SUB_P256_TAC,["resx";"ww";"zzx1"]);
  P256cb_macro(MJM_SUB_P256_TAC,["t1";"zzx2";"zzx1"]); P256cb_steps 4;
  P256cb_mul("resz",160); P256cb_steps 2; P256cb_group MCB_JM_GROUP.(14);
  P256cb_macro(MJM_SUB_P256_TAC,["resx";"resx";"zzx2"]);
  P256cb_macro(MJM_SUB_P256_TAC,["t2";"zzx1";"resx"]); P256cb_steps 4;
  P256cb_mul("t1",96); P256cb_steps 2; P256cb_group MCB_JM_GROUP.(15);
  P256cb_steps 4; P256cb_mul("t2",128); P256cb_steps 2;
  P256cb_macro(MJM_SUB_P256_TAC,["resy";"t2";"t1"]);
  P256cb_macro(MJM_COPY4_TAC,["x_3";"resx"]);
  P256cb_macro(MJM_COPY4_TAC,["y_3";"resy"]);
  P256cb_macro(MJM_COPY4_TAC,["z_3";"resz"]); P256cb_steps 7];;

let P256_CB_JD_BODY_TAC =
  P256_CB_ACTIONS_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC
   (MBL_MONTMUL_TAC,MBL_MONTSQR_TAC,56);;

let P256_CB_JM_BODY_TAC =
  P256_CB_ACTIONS_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC
   (MBL_MONTMUL_TAC,MBL_MONTSQR_TAC,56);;

let P256_MONTJSCALARMULBASE_JDOUBLE = time prove
 (p256_montjscalarmulbase_jdouble_goal,
  P256_CB_ROUTINE_INTRO_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC
   p256_cb_jd_vars 344 ALL_TAC THEN
  X86_STEPS_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC (1--21) THEN
  P256_CB256_SCAN_INIT_TAC THEN
  P256_CB_JD_BODY_TAC mcb_jd_body THEN
  P256_CB256_TAIL_TAC
   P256_MONTJSCALARMULBASE_ROUTINES_EXEC 128 `out:int64` 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    CONJ_TAC THENL
     [P256_CB_JD_POINT_TAC ("s"^string_of_int(p256_cb_state_num (asl,w)));
      P256_CB_SEL_TAC]));;

let P256_MONTJSCALARMULBASE_JMIXADD = time prove
 (p256_montjscalarmulbase_jmixadd_goal,
  P256_CB_ROUTINE_INTRO_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC
   p256_cb_jm_vars 344 ALL_TAC THEN
  X86_STEPS_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC (1--22) THEN
  P256_CB256_SCAN_INIT_TAC THEN
  P256_CB_JM_BODY_TAC mcb_jm_body THEN
  P256_CB256_TAIL_TAC
   P256_MONTJSCALARMULBASE_ROUTINES_EXEC 64 `p2:int64` 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    CONJ_TAC THENL
     [P256_CB_JM_POINT_TAC ("s"^string_of_int(p256_cb_state_num (asl,w)));
      P256_CB_SEL_TAC]));;

let P256_MONTJSCALARMULBASE_SELECT = time prove
 (p256_montjscalarmulbase_select_goal,
  P256_CB_SELECT_INTRO_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC
   ALL_TAC THEN
  X86_STEPS_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC (1--9) THEN
  P256_CB256_SCAN_INIT_TAC THEN
  MAP_EVERY (fun g ->
    P256_CB_GEN_GROUP_STEP_TAC P256_MONTJSCALARMULBASE_ROUTINES_EXEC
     MCB_SEL_GROUP.(g))
   (0--31) THEN
  P256_CB256_TAIL_TAC
   P256_MONTJSCALARMULBASE_ROUTINES_EXEC 128 `out:int64` 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN P256_CB_SEL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main code.                                             *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmulbase_config =
  {p256_cb_tmc = p256_montjscalarmulbase_tmc;
   p256_cb_exec = P256_MONTJSCALARMULBASE_EXEC;
   p256_cb_routines = p256_montjscalarmulbase_routines_mc;
   p256_cb_jd = P256_MONTJSCALARMULBASE_JDOUBLE;
   p256_cb_jm = P256_MONTJSCALARMULBASE_JMIXADD;
   p256_cb_sel = P256_MONTJSCALARMULBASE_SELECT;
   p256_cb_jmoff = 0x18aa;
   p256_cb_seloff = 0x2743;
   p256_cb_fb = 352;
   p256_cb_bytes_loaded = P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
   p256_cb_table = P256_MONTJSCALARMULBASE_TABLE_LEMMA};;

let P256_MONTJSCALARMULBASE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        riprel32_within_bounds tables (pc + 0x157) /\
        ALL (nonoverlapping (stackpointer,672))
            [(word pc,0x4db0); (word tables,41024); (res,96);
             (scalar,32)] /\
        ALL (nonoverlapping (res,96)) [(word pc,0x4db0)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p256_montjscalarmulbase_tmc pc tables) /\
                  read RIP s = word(pc + 0x11) /\
                  bytes_loaded s (word tables)
                    p256_montjscalarmulbase_table_data /\
                  read RSP s = word_add stackpointer (word 352) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,4) s = n)
             (\s. read RIP s = word (pc + 0x107e) /\
                  represents_p256 (group_pow p256_group G_256 n)
                       (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(stackpointer,672)])`,
  P256_CB_DRIVER_TAC p256_montjscalarmulbase_config);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

(* The standard ABI subroutine theorem, first with the precise SIMD frame
   that the Windows wrapper needs, as it saves only xmm6-xmm15. *)

let p256_montjscalarmulbase_noibt_goal =
 `!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 343) /\
    ALL (nonoverlapping (word_sub stackpointer (word 720),720))
        [(word pc,LENGTH (p256_montjscalarmulbase_tmc pc tables));
         (word tables,41024); (scalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,LENGTH (p256_montjscalarmulbase_tmc pc tables));
         (word_sub stackpointer (word 720),728)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmulbase_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,4) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p256 (group_pow p256_group G_256 n)
                   (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 720),720)])`;;

let P256_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA = time prove
 (p256_cb_simd_frame 15 p256_montjscalarmulbase_noibt_goal,
  REWRITE_TAC[P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P256_MONTJSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P256_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P256_MONTJSCALARMULBASE_EXEC]
    P256_MONTJSCALARMULBASE_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 720);;

let P256_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT = time prove
 (p256_montjscalarmulbase_noibt_goal,
  P256_CB_FRAME_WEAKEN_TAC
   P256_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA);;

(* Bridge equation relating the IBT mc to the trimmed mc, for ADD_IBT_RULE
   on these relocatable (pc- and table-parametrized) mcs. *)

let P256_MONTJSCALARMULBASE_MC_BRIDGE = prove
 (`!pc tables. p256_montjscalarmulbase_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p256_montjscalarmulbase_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_montjscalarmulbase_mc;
              p256_montjscalarmulbase_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &343:int = &pc + &347`]);;

let LENGTH_P256_MONTJSCALARMULBASE_MC = prove
 (`!pc tables. LENGTH (p256_montjscalarmulbase_mc pc tables) = 0x4db4`,
  REWRITE_TAC[P256_MONTJSCALARMULBASE_MC_BRIDGE; LENGTH_APPEND; LENGTH;
              fst P256_MONTJSCALARMULBASE_EXEC] THEN ARITH_TAC);;

let P256_MONTJSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 347) /\
    ALL (nonoverlapping (word_sub stackpointer (word 720),720))
        [(word pc,LENGTH (p256_montjscalarmulbase_mc pc tables));
         (word tables,41024); (scalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,LENGTH (p256_montjscalarmulbase_mc pc tables));
         (word_sub stackpointer (word 720),728)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmulbase_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,4) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p256 (group_pow p256_group G_256 n)
                   (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :> bytes(word_sub stackpointer (word 720),720)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P256_MONTJSCALARMULBASE_EXEC]
      P256_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

(* The Windows entry prepends an ABI dispatcher to the standard ABI body:
   it saves rdi, rsi and xmm6-xmm15, calls the standard code and restores
   them. *)

let p256_montjscalarmulbase_windows_mc,_ =
  define_assert_relocs_from_elf
    "p256_montjscalarmulbase_windows_mc"
    "x86/p256/p256_montjscalarmulbase.obj"
    (fun b ADDR -> p256_montjscalarmulbase_body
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
        0xe8; 0x49; 0x00; 0x00; 0x00;
                                 (* CALL (Imm32 (word 73)) *)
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
        0xc3]                    (* RET *)
       b ADDR);;

let p256_montjscalarmulbase_windows_tmc =
  define_trimmed "p256_montjscalarmulbase_windows_tmc"
                 p256_montjscalarmulbase_windows_mc;;

let WINDOWS_P256_MONTJSCALARMULBASE_EXEC =
  X86_MK_EXEC_RULE p256_montjscalarmulbase_windows_tmc;;

let P256_MONTJSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 499) /\
    ALL (nonoverlapping (word_sub stackpointer (word 912),912))
        [(word pc,LENGTH (p256_montjscalarmulbase_windows_tmc pc tables));
         (word tables,41024); (scalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,LENGTH (p256_montjscalarmulbase_windows_tmc pc tables));
         (word_sub stackpointer (word 912),920)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmulbase_windows_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,4) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p256 (group_pow p256_group G_256 n)
                   (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 912),912)])`,
  P256_CB_WINDOWS_CORRECT_TAC
   (p256_montjscalarmulbase_windows_tmc,
    WINDOWS_P256_MONTJSCALARMULBASE_EXEC)
   (p256_montjscalarmulbase_tmc,P256_MONTJSCALARMULBASE_EXEC,
    P256_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA)
   P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA 912 (15,0x9c,17,31));;

let P256_MONTJSCALARMULBASE_WINDOWS_MC_BRIDGE = prove
 (`!pc tables. p256_montjscalarmulbase_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p256_montjscalarmulbase_windows_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_montjscalarmulbase_windows_mc;
              p256_montjscalarmulbase_windows_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &499:int = &pc + &503`]);;

let LENGTH_P256_MONTJSCALARMULBASE_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH (p256_montjscalarmulbase_windows_mc pc tables) = 0x4e50`,
  REWRITE_TAC[P256_MONTJSCALARMULBASE_WINDOWS_MC_BRIDGE; LENGTH_APPEND;
              LENGTH; fst WINDOWS_P256_MONTJSCALARMULBASE_EXEC] THEN
  ARITH_TAC);;

let P256_MONTJSCALARMULBASE_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 503) /\
    ALL (nonoverlapping (word_sub stackpointer (word 912),912))
        [(word pc,LENGTH (p256_montjscalarmulbase_windows_mc pc tables));
         (word tables,41024); (scalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,LENGTH (p256_montjscalarmulbase_windows_mc pc tables));
         (word_sub stackpointer (word 912),920)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmulbase_windows_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,4) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p256 (group_pow p256_group G_256 n)
                   (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 912),912)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P256_MONTJSCALARMULBASE_EXEC]
      P256_MONTJSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

(* The local routines. Each is simulated instruction by instruction from
   its entry to its return, the calls of the local field operations by
   their safety theorems. No address and no branch depends on bf or neg:
   the scan loads every table entry and bf only enters the masks. *)

let MCB_LOCAL_ROUTINE_SAFE_TAC =
  P256_CB_SAFE_ROUTINE_TAC p256_cb_blob
   (0x38c8,bignum_montmul_p256_tmc,
    P256_CB_LOCAL_SAFE
     (bignum_montmul_p256_tmc,
      BIGNUM_MONTMUL_P256_NOIBT_SUBROUTINE_SAFE,
      BIGNUM_MONTMUL_P256_SAFE,`[RBX; R12; R13; R14; R15]`,40))
   (0x3b0a,bignum_montsqr_p256_tmc,
    P256_CB_LOCAL_SAFE
     (bignum_montsqr_p256_tmc,
      BIGNUM_MONTSQR_P256_NOIBT_SUBROUTINE_SAFE,
      BIGNUM_MONTSQR_P256_SAFE,`[RBX; RBP; R12; R13; R14; R15]`,48))
   ALL_TAC;;

let P256_MONTJSCALARMULBASE_JDOUBLE_SAFE = time prove
 (p256_cb_jdouble_safe_goal
   (lhs(concl p256_montjscalarmulbase_routines_mc)) 0 344,
  MCB_LOCAL_ROUTINE_SAFE_TAC 344);;

let P256_MONTJSCALARMULBASE_JMIXADD_SAFE = time prove
 (p256_cb_jmixadd_safe_goal
   (lhs(concl p256_montjscalarmulbase_routines_mc)) 0x18aa 344,
  MCB_LOCAL_ROUTINE_SAFE_TAC 344);;

let P256_MONTJSCALARMULBASE_SELECT_SAFE = time prove
 (p256_cb_select_safe_goal
   (lhs(concl p256_montjscalarmulbase_routines_mc)) 0x2743,
  P256_CB_SAFE_SELECT_TAC p256_cb_blob ALL_TAC);;

(* The main code. *)

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`41024`]
    ~keep_maychanges:true
    (assoc "p256_montjscalarmulbase" subroutine_signatures)
    P256_MONTJSCALARMULBASE_CORRECT
    P256_MONTJSCALARMULBASE_EXEC;;

let P256_MONTJSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           riprel32_within_bounds tables (pc + 343) /\
           ALL (nonoverlapping (stackpointer,672))
           [word pc,19888; word tables,41024; res,96; scalar,32] /\
           ALL (nonoverlapping (res,96)) [word pc,19888]
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc)
                    (p256_montjscalarmulbase_tmc pc tables) /\
                    read RIP s = word (pc + 17) /\
                    bytes_loaded s (word tables)
                    p256_montjscalarmulbase_table_data /\
                    read RSP s = word_add stackpointer (word 352) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 4222) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,32; res,96; stackpointer,672;
                          word tables,41024]
                         [res,96; stackpointer,672]))
               (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                MAYCHANGE
                [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                 ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
                MAYCHANGE
                [memory :> bytes (res,96);
                 memory :> bytes (stackpointer,672)])`,
  ASSERT_CONCL_TAC full_spec THEN
  P256_CB_MAIN_SAFE_TAC p256_montjscalarmulbase_config
   P256_MONTJSCALARMULBASE_JDOUBLE_SAFE
   P256_MONTJSCALARMULBASE_JMIXADD_SAFE
   P256_MONTJSCALARMULBASE_SELECT_SAFE);;

(* The subroutine, first with the precise SIMD frame. *)

let p256_montjscalarmulbase_noibt_safe_goal =
 `exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 343) /\
        ALL (nonoverlapping (word_sub stackpointer (word 720),720))
        [word pc,LENGTH (p256_montjscalarmulbase_tmc pc tables);
         word tables,41024; scalar,32] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmulbase_tmc pc tables);
         word_sub stackpointer (word 720),728]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p256_montjscalarmulbase_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p256_montjscalarmulbase_table_data /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar res tables pc
                        (word_sub stackpointer (word 720))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,32; res,96;
                         word_sub stackpointer (word 720),728;
                         word tables,41024]
                        [res,96; word_sub stackpointer (word 720),720]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 720),720)])`;;

let P256_MONTJSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA = time prove
 (p256_cb_simd_frame 15 p256_montjscalarmulbase_noibt_safe_goal,
  REWRITE_TAC[P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P256_MONTJSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P256_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P256_MONTJSCALARMULBASE_EXEC]
    P256_MONTJSCALARMULBASE_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 720 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P256_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_SAFE = time prove
 (p256_montjscalarmulbase_noibt_safe_goal,
  P256_CB_FRAME_WEAKEN_SAFE_TAC
   P256_MONTJSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA);;

let P256_MONTJSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 347) /\
        ALL (nonoverlapping (word_sub stackpointer (word 720),720))
        [word pc,LENGTH (p256_montjscalarmulbase_mc pc tables);
         word tables,41024; scalar,32] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmulbase_mc pc tables);
         word_sub stackpointer (word 720),728]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p256_montjscalarmulbase_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p256_montjscalarmulbase_table_data /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar res tables pc
                        (word_sub stackpointer (word 720))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,32; res,96;
                         word_sub stackpointer (word 720),728;
                         word tables,41024]
                        [res,96; word_sub stackpointer (word 720),720]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 720),720)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P256_MONTJSCALARMULBASE_EXEC]
      P256_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_SAFE)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 499) /\
        ALL (nonoverlapping (word_sub stackpointer (word 912),912))
        [word pc,LENGTH (p256_montjscalarmulbase_windows_tmc pc tables);
         word tables,41024; scalar,32] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmulbase_windows_tmc pc tables);
         word_sub stackpointer (word 912),920]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p256_montjscalarmulbase_windows_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p256_montjscalarmulbase_table_data /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [res; scalar] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar res tables pc
                        (word_sub stackpointer (word 912))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,32; res,96;
                         word_sub stackpointer (word 912),920;
                         word tables,41024]
                        [res,96; word_sub stackpointer (word 912),912]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 912),912)])`,
  P256_CB_WINDOWS_SAFE_TAC
   (p256_montjscalarmulbase_windows_tmc,
    WINDOWS_P256_MONTJSCALARMULBASE_EXEC)
   (p256_montjscalarmulbase_tmc,P256_MONTJSCALARMULBASE_EXEC,
    P256_MONTJSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA)
   P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA 912 (15,0x9c,17,31));;

let P256_MONTJSCALARMULBASE_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 503) /\
        ALL (nonoverlapping (word_sub stackpointer (word 912),912))
        [word pc,LENGTH (p256_montjscalarmulbase_windows_mc pc tables);
         word tables,41024; scalar,32] /\
        ALL (nonoverlapping (res,96))
        [word pc,LENGTH (p256_montjscalarmulbase_windows_mc pc tables);
         word_sub stackpointer (word 912),920]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p256_montjscalarmulbase_windows_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p256_montjscalarmulbase_table_data /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [res; scalar] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar res tables pc
                        (word_sub stackpointer (word 912))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,32; res,96;
                         word_sub stackpointer (word 912),920;
                         word tables,41024]
                        [res,96; word_sub stackpointer (word 912),912]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,96);
              memory :> bytes (word_sub stackpointer (word 912),912)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P256_MONTJSCALARMULBASE_EXEC]
      P256_MONTJSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE)));;
