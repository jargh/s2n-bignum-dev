(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-521 generator by a four-table signed  *)
(* comb (tables of 8, 8, 8 and 9 teeth at spacing 16, so 16 columns), with   *)
(* all 64 table lookups done by AVX2 byte-plane selections, in plain         *)
(* (non-Montgomery) Jacobian coordinates. The main code recodes the scalar   *)
(* (k = n mod n_521 by a call of bignum_mod_n521_9, K = k or n_521 - k,      *)
(* whichever is odd), computes the indices and negation masks of all the     *)
(* lookups (a loop over the 16 columns), looks up the entries (calls of two  *)
(* local pass routines over the byte planes of a 128-entry or of the         *)
(* 256-entry table) and calls the local column routines (column_top for      *)
(* column 15, column for columns 14..1, column_last for column 0), and       *)
(* finally halves and conditionally negates the y coordinate. The column     *)
(* routines are call sequences of byte-identical local copies of             *)
(* bignum_mul_p521, bignum_sqr_p521, bignum_add_p521, bignum_sub_p521 and    *)
(* bignum_double_p521 and of two new routines for 2 * a - b and 4 * a; their *)
(* computations are the let-chains of x86/proofs/utils/p521_comb4_common.ml, *)
(* which also has the mathematics of the comb (the states represent the     *)
(* intended multiples and no addition before the last is exceptional).       *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/p521_comb4_common.ml";;
needs "x86/proofs/bignum_mul_p521.ml";;
needs "x86/proofs/bignum_sqr_p521.ml";;
needs "x86/proofs/bignum_add_p521.ml";;
needs "x86/proofs/bignum_sub_p521.ml";;
needs "x86/proofs/bignum_double_p521.ml";;
needs "x86/proofs/bignum_mod_n521_9.ml";;

(* Below, & is the integer injection unless stated otherwise. *)

prioritize_int();;
prioritize_num();;

(**** print_literal_relocs_from_elf "x86/p521/p521_jscalarmulbase.o";;
 ****)

let p521_jscalarmulbase_body : 'a. int list -> (int list -> 'a) ->
                               (string * int -> 'a) -> 'a list =
  fun prefix b ADDR -> [b(prefix @ [
  0x41; 0x57;              (* PUSH (% r15) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x81; 0xec; 0x58; 0x1e; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 7768)) *)
  0x48; 0x89; 0xbc; 0x24; 0x40; 0x1e; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,7744))) (% rdi) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6208)) *)
  0xe8; 0xf0; 0x4b; 0x00; 0x00;
                           (* CALL (Imm32 (word 19440)) *)
  0x48; 0xba; 0x09; 0x64; 0x38; 0x91; 0x1e; 0xb7; 0x6f; 0xbb;
                           (* MOV (% rdx) (Imm64 (word 13506215149420700681)) *)
  0x48; 0x2b; 0x94; 0x24; 0x40; 0x18; 0x00; 0x00;
                           (* SUB (% rdx) (Memop Quadword (%% (rsp,6208))) *)
  0x48; 0x89; 0x94; 0x24; 0x88; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6280))) (% rdx) *)
  0x48; 0xba; 0xae; 0x47; 0x9c; 0x89; 0xb8; 0xc9; 0xb5; 0x3b;
                           (* MOV (% rdx) (Imm64 (word 4302566813442262958)) *)
  0x48; 0x1b; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,6216))) *)
  0x48; 0x89; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6288))) (% rdx) *)
  0x48; 0xba; 0xd0; 0xa5; 0x09; 0xf7; 0x48; 0x01; 0xcc; 0x7f;
                           (* MOV (% rdx) (Imm64 (word 9208736750959699408)) *)
  0x48; 0x1b; 0x94; 0x24; 0x50; 0x18; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,6224))) *)
  0x48; 0x89; 0x94; 0x24; 0x98; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6296))) (% rdx) *)
  0x48; 0xba; 0x6b; 0x96; 0x2f; 0xbf; 0x83; 0x87; 0x86; 0x51;
                           (* MOV (% rdx) (Imm64 (word 5874531763869423211)) *)
  0x48; 0x1b; 0x94; 0x24; 0x58; 0x18; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,6232))) *)
  0x48; 0x89; 0x94; 0x24; 0xa0; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6304))) (% rdx) *)
  0x48; 0xc7; 0xc2; 0xfa; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967290)) *)
  0x48; 0x1b; 0x94; 0x24; 0x60; 0x18; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,6240))) *)
  0x48; 0x89; 0x94; 0x24; 0xa8; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6312))) (% rdx) *)
  0x48; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967295)) *)
  0x48; 0x1b; 0x94; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,6248))) *)
  0x48; 0x89; 0x94; 0x24; 0xb0; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6320))) (% rdx) *)
  0x48; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967295)) *)
  0x48; 0x1b; 0x94; 0x24; 0x70; 0x18; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,6256))) *)
  0x48; 0x89; 0x94; 0x24; 0xb8; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6328))) (% rdx) *)
  0x48; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967295)) *)
  0x48; 0x1b; 0x94; 0x24; 0x78; 0x18; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,6264))) *)
  0x48; 0x89; 0x94; 0x24; 0xc0; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6336))) (% rdx) *)
  0x48; 0xc7; 0xc2; 0xff; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 511)) *)
  0x48; 0x1b; 0x94; 0x24; 0x80; 0x18; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,6272))) *)
  0x48; 0x89; 0x94; 0x24; 0xc8; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6344))) (% rdx) *)
  0x8b; 0x84; 0x24; 0x40; 0x18; 0x00; 0x00;
                           (* MOV (% eax) (Memop Doubleword (%% (rsp,6208))) *)
  0xf7; 0xd0;              (* NOT (% eax) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x48; 0x1e; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,7752))) (% rax) *)
  0x48; 0x85; 0xc0;        (* TEST (% rax) (% rax) *)
  0x4c; 0x8b; 0x84; 0x24; 0x40; 0x18; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,6208))) *)
  0x4c; 0x0f; 0x45; 0x84; 0x24; 0x88; 0x18; 0x00; 0x00;
                           (* CMOVNE (% r8) (Memop Quadword (%% (rsp,6280))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,6216))) *)
  0x4c; 0x0f; 0x45; 0x8c; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* CMOVNE (% r9) (Memop Quadword (%% (rsp,6288))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x50; 0x18; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,6224))) *)
  0x4c; 0x0f; 0x45; 0x94; 0x24; 0x98; 0x18; 0x00; 0x00;
                           (* CMOVNE (% r10) (Memop Quadword (%% (rsp,6296))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x58; 0x18; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,6232))) *)
  0x4c; 0x0f; 0x45; 0x9c; 0x24; 0xa0; 0x18; 0x00; 0x00;
                           (* CMOVNE (% r11) (Memop Quadword (%% (rsp,6304))) *)
  0x48; 0x8b; 0x9c; 0x24; 0x60; 0x18; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,6240))) *)
  0x48; 0x0f; 0x45; 0x9c; 0x24; 0xa8; 0x18; 0x00; 0x00;
                           (* CMOVNE (% rbx) (Memop Quadword (%% (rsp,6312))) *)
  0x48; 0x8b; 0xac; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,6248))) *)
  0x48; 0x0f; 0x45; 0xac; 0x24; 0xb0; 0x18; 0x00; 0x00;
                           (* CMOVNE (% rbp) (Memop Quadword (%% (rsp,6320))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x70; 0x18; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,6256))) *)
  0x4c; 0x0f; 0x45; 0xac; 0x24; 0xb8; 0x18; 0x00; 0x00;
                           (* CMOVNE (% r13) (Memop Quadword (%% (rsp,6328))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x78; 0x18; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,6264))) *)
  0x4c; 0x0f; 0x45; 0xb4; 0x24; 0xc0; 0x18; 0x00; 0x00;
                           (* CMOVNE (% r14) (Memop Quadword (%% (rsp,6336))) *)
  0x4c; 0x8b; 0xbc; 0x24; 0x80; 0x18; 0x00; 0x00;
                           (* MOV (% r15) (Memop Quadword (%% (rsp,6272))) *)
  0x4c; 0x0f; 0x45; 0xbc; 0x24; 0xc8; 0x18; 0x00; 0x00;
                           (* CMOVNE (% r15) (Memop Quadword (%% (rsp,6344))) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x49; 0x0f; 0xac; 0xdb; 0x01;
                           (* SHRD (% r11) (% rbx) (Imm8 (word 1)) *)
  0x48; 0x0f; 0xac; 0xeb; 0x01;
                           (* SHRD (% rbx) (% rbp) (Imm8 (word 1)) *)
  0x4c; 0x0f; 0xac; 0xed; 0x01;
                           (* SHRD (% rbp) (% r13) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xf5; 0x01;
                           (* SHRD (% r13) (% r14) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xfe; 0x01;
                           (* SHRD (% r14) (% r15) (Imm8 (word 1)) *)
  0x49; 0xd1; 0xef;        (* SHR (% r15) (Imm8 (word 1)) *)
  0x49; 0x81; 0xcf; 0x00; 0x80; 0x00; 0x00;
                           (* OR (% r15) (Imm32 (word 32768)) *)
  0x4c; 0x89; 0x84; 0x24; 0x40; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6208))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6216))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x50; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6224))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x58; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6232))) (% r11) *)
  0x48; 0x89; 0x9c; 0x24; 0x60; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6240))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6248))) (% rbp) *)
  0x4c; 0x89; 0xac; 0x24; 0x70; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6256))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x78; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6264))) (% r14) *)
  0x4c; 0x89; 0xbc; 0x24; 0x80; 0x18; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,6272))) (% r15) *)
  0x4c; 0x8b; 0x84; 0x24; 0x40; 0x18; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,6208))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,6216))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x50; 0x18; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,6224))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x58; 0x18; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,6232))) *)
  0x48; 0x8b; 0x9c; 0x24; 0x60; 0x18; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,6240))) *)
  0x48; 0x8b; 0xac; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,6248))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x70; 0x18; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,6256))) *)
  0x4c; 0x8b; 0xac; 0x24; 0x78; 0x18; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,6264))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x80; 0x18; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,6272))) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x89; 0x8c; 0x24; 0xf0; 0x1d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,7664))) (% rcx) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x1d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7600)) *)
  0x31; 0xd2;              (* XOR (% edx) (% edx) *)
  0x4c; 0x89; 0xf0;        (* MOV (% rax) (% r14) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x48; 0xc1; 0xe8; 0x30;  (* SHR (% rax) (Imm8 (word 48)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x48; 0xc1; 0xe8; 0x20;  (* SHR (% rax) (Imm8 (word 32)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x48; 0xc1; 0xe8; 0x10;  (* SHR (% rax) (Imm8 (word 16)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x48; 0xc1; 0xe8; 0x30;  (* SHR (% rax) (Imm8 (word 48)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x48; 0xc1; 0xe8; 0x20;  (* SHR (% rax) (Imm8 (word 32)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x48; 0xc1; 0xe8; 0x10;  (* SHR (% rax) (Imm8 (word 16)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x89; 0xd0;              (* MOV (% eax) (% edx) *)
  0xc1; 0xe8; 0x07;        (* SHR (% eax) (Imm8 (word 7)) *)
  0x83; 0xf0; 0x01;        (* XOR (% eax) (Imm8 (word 1)) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc2;              (* XOR (% edx) (% eax) *)
  0x83; 0xe2; 0x7f;        (* AND (% edx) (Imm8 (word 127)) *)
  0x88; 0x57; 0x10;        (* MOV (Memop Byte (%% (rdi,16))) (% dl) *)
  0x88; 0x47; 0x60;        (* MOV (Memop Byte (%% (rdi,96))) (% al) *)
  0x31; 0xd2;              (* XOR (% edx) (% edx) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x48; 0x89; 0xe8;        (* MOV (% rax) (% rbp) *)
  0x48; 0xc1; 0xe8; 0x30;  (* SHR (% rax) (Imm8 (word 48)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x48; 0x89; 0xe8;        (* MOV (% rax) (% rbp) *)
  0x48; 0xc1; 0xe8; 0x20;  (* SHR (% rax) (Imm8 (word 32)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x48; 0x89; 0xe8;        (* MOV (% rax) (% rbp) *)
  0x48; 0xc1; 0xe8; 0x10;  (* SHR (% rax) (Imm8 (word 16)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x48; 0x89; 0xe8;        (* MOV (% rax) (% rbp) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x48; 0x89; 0xd8;        (* MOV (% rax) (% rbx) *)
  0x48; 0xc1; 0xe8; 0x30;  (* SHR (% rax) (Imm8 (word 48)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x48; 0x89; 0xd8;        (* MOV (% rax) (% rbx) *)
  0x48; 0xc1; 0xe8; 0x20;  (* SHR (% rax) (Imm8 (word 32)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x48; 0x89; 0xd8;        (* MOV (% rax) (% rbx) *)
  0x48; 0xc1; 0xe8; 0x10;  (* SHR (% rax) (Imm8 (word 16)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x89; 0xd0;              (* MOV (% eax) (% edx) *)
  0xc1; 0xe8; 0x07;        (* SHR (% eax) (Imm8 (word 7)) *)
  0x83; 0xf0; 0x01;        (* XOR (% eax) (Imm8 (word 1)) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc2;              (* XOR (% edx) (% eax) *)
  0x83; 0xe2; 0x7f;        (* AND (% edx) (Imm8 (word 127)) *)
  0x88; 0x57; 0x20;        (* MOV (Memop Byte (%% (rdi,32))) (% dl) *)
  0x88; 0x47; 0x70;        (* MOV (Memop Byte (%% (rdi,112))) (% al) *)
  0x31; 0xd2;              (* XOR (% edx) (% edx) *)
  0x48; 0x89; 0xd8;        (* MOV (% rax) (% rbx) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x48; 0xc1; 0xe8; 0x30;  (* SHR (% rax) (Imm8 (word 48)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x48; 0xc1; 0xe8; 0x20;  (* SHR (% rax) (Imm8 (word 32)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x48; 0xc1; 0xe8; 0x10;  (* SHR (% rax) (Imm8 (word 16)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x48; 0xc1; 0xe8; 0x30;  (* SHR (% rax) (Imm8 (word 48)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x48; 0xc1; 0xe8; 0x20;  (* SHR (% rax) (Imm8 (word 32)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x48; 0xc1; 0xe8; 0x10;  (* SHR (% rax) (Imm8 (word 16)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x89; 0xd0;              (* MOV (% eax) (% edx) *)
  0xc1; 0xe8; 0x07;        (* SHR (% eax) (Imm8 (word 7)) *)
  0x83; 0xf0; 0x01;        (* XOR (% eax) (Imm8 (word 1)) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc2;              (* XOR (% edx) (% eax) *)
  0x83; 0xe2; 0x7f;        (* AND (% edx) (Imm8 (word 127)) *)
  0x88; 0x57; 0x30;        (* MOV (Memop Byte (%% (rdi,48))) (% dl) *)
  0x88; 0x87; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Byte (%% (rdi,128))) (% al) *)
  0x31; 0xd2;              (* XOR (% edx) (% edx) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x48; 0xc1; 0xe8; 0x30;  (* SHR (% rax) (Imm8 (word 48)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x48; 0xc1; 0xe8; 0x20;  (* SHR (% rax) (Imm8 (word 32)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x48; 0xc1; 0xe8; 0x10;  (* SHR (% rax) (Imm8 (word 16)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0xc1; 0xe8; 0x30;  (* SHR (% rax) (Imm8 (word 48)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0xc1; 0xe8; 0x20;  (* SHR (% rax) (Imm8 (word 32)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0xc1; 0xe8; 0x10;  (* SHR (% rax) (Imm8 (word 16)) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x8d; 0x14; 0x50;        (* LEA (% edx) (%%% (rax,1,rdx)) *)
  0x89; 0xd0;              (* MOV (% eax) (% edx) *)
  0xc1; 0xe8; 0x08;        (* SHR (% eax) (Imm8 (word 8)) *)
  0x83; 0xf0; 0x01;        (* XOR (% eax) (Imm8 (word 1)) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc2;              (* XOR (% edx) (% eax) *)
  0x81; 0xe2; 0xff; 0x00; 0x00; 0x00;
                           (* AND (% edx) (Imm32 (word 255)) *)
  0x88; 0x17;              (* MOV (Memop Byte (%% (rdi,0))) (% dl) *)
  0x88; 0x47; 0x50;        (* MOV (Memop Byte (%% (rdi,80))) (% al) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x49; 0x0f; 0xac; 0xdb; 0x01;
                           (* SHRD (% r11) (% rbx) (Imm8 (word 1)) *)
  0x48; 0x0f; 0xac; 0xeb; 0x01;
                           (* SHRD (% rbx) (% rbp) (Imm8 (word 1)) *)
  0x4c; 0x0f; 0xac; 0xe5; 0x01;
                           (* SHRD (% rbp) (% r12) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xec; 0x01;
                           (* SHRD (% r12) (% r13) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xf5; 0x01;
                           (* SHRD (% r13) (% r14) (Imm8 (word 1)) *)
  0x49; 0xd1; 0xee;        (* SHR (% r14) (Imm8 (word 1)) *)
  0x48; 0x83; 0xc7; 0x01;  (* ADD (% rdi) (Imm8 (word 1)) *)
  0x83; 0xc1; 0x01;        (* ADD (% ecx) (Imm8 (word 1)) *)
  0x83; 0xf9; 0x10;        (* CMP (% ecx) (Imm8 (word 16)) *)
  0x0f; 0x85; 0xdb; 0xfd; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966747)) *)
  0xf6; 0x94; 0x24; 0x1f; 0x1e; 0x00; 0x00;
                           (* NOT (Memop Byte (%% (rsp,7711))) *)
  0xf6; 0x94; 0x24; 0x2f; 0x1e; 0x00; 0x00;
                           (* NOT (Memop Byte (%% (rsp,7727))) *)
  0xf6; 0x94; 0x24; 0x3f; 0x1e; 0x00; 0x00;
                           (* NOT (Memop Byte (%% (rsp,7743))) *)
  0xf6; 0x94; 0x24; 0x0f; 0x1e; 0x00; 0x00;
                           (* NOT (Memop Byte (%% (rsp,7695))) *)
  0x4c; 0x8d; 0x3d]); ADDR ("WHOLE_READONLY_data",(-4)); b[
                           (* LEA (% r15) (Riprel (word_sx (iword (&WHOLE_READONLY_data - (&pc + &1236))))) *)
  0x49; 0x8d; 0xb7; 0x00; 0xc6; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r15,50688)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7600)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x00; 0x1e; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,7680)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x30; 0x0f; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3888)) *)
  0x49; 0x8d; 0x87; 0x00; 0x4a; 0x01; 0x00;
                           (* LEA (% rax) (%% (r15,84480)) *)
  0xe8; 0x41; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9537)) *)
  0x49; 0x8d; 0x37;        (* LEA (% rsi) (%% (r15,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc8; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7624)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x18; 0x1e; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,7704)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x49; 0x8d; 0x87; 0x00; 0x4a; 0x01; 0x00;
                           (* LEA (% rax) (%% (r15,84480)) *)
  0xe8; 0x10; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6672)) *)
  0x49; 0x8d; 0xb7; 0x00; 0x42; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r15,16896)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7640)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x28; 0x1e; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,7720)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x49; 0x8d; 0x87; 0x00; 0x4a; 0x01; 0x00;
                           (* LEA (% rax) (%% (r15,84480)) *)
  0xe8; 0xe5; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6629)) *)
  0x49; 0x8d; 0xb7; 0x00; 0x84; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r15,33792)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe8; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7656)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x38; 0x1e; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,7736)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x49; 0x8d; 0x87; 0x00; 0x4a; 0x01; 0x00;
                           (* LEA (% rax) (%% (r15,84480)) *)
  0xe8; 0xba; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6586)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x48; 0x8d; 0xac; 0x24; 0xd0; 0x0b; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,3024)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x20; 0x0a; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,2592)) *)
  0x4c; 0x8d; 0xac; 0x24; 0xa0; 0x17; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,6048)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x10; 0x17; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,5904)) *)
  0xe8; 0x9c; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1180)) *)
  0x48; 0x8d; 0xac; 0x24; 0x20; 0x0a; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,2592)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x70; 0x08; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,2160)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x10; 0x17; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,5904)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x80; 0x16; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,5760)) *)
  0xe8; 0xd6; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2518)) *)
  0x48; 0x8d; 0xac; 0x24; 0x70; 0x08; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,2160)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,1728)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x80; 0x16; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,5760)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0xf0; 0x15; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,5616)) *)
  0xe8; 0xb1; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2481)) *)
  0x48; 0x8d; 0xac; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,1728)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,1296)) *)
  0x4c; 0x8d; 0xac; 0x24; 0xf0; 0x15; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,5616)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x60; 0x15; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,5472)) *)
  0xe8; 0x8c; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2444)) *)
  0x48; 0x8d; 0xac; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,1296)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,864)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x60; 0x15; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,5472)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0xd0; 0x14; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,5328)) *)
  0xe8; 0x67; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2407)) *)
  0x48; 0x8d; 0xac; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,864)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,432)) *)
  0x4c; 0x8d; 0xac; 0x24; 0xd0; 0x14; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,5328)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x40; 0x14; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,5184)) *)
  0xe8; 0x42; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2370)) *)
  0x48; 0x8d; 0xac; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,432)) *)
  0x4c; 0x8d; 0x24; 0x24;  (* LEA (% r12) (%% (rsp,0)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x40; 0x14; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,5184)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0xb0; 0x13; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,5040)) *)
  0xe8; 0x21; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2337)) *)
  0x49; 0x8d; 0x37;        (* LEA (% rsi) (%% (r15,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7616)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x10; 0x1e; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,7696)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,432)) *)
  0x49; 0x8d; 0x87; 0x00; 0x4a; 0x01; 0x00;
                           (* LEA (% rax) (%% (r15,84480)) *)
  0xe8; 0x91; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6289)) *)
  0x49; 0x8d; 0xb7; 0x00; 0x42; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r15,16896)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7632)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x20; 0x1e; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,7712)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,576)) *)
  0x49; 0x8d; 0x87; 0x00; 0x4a; 0x01; 0x00;
                           (* LEA (% rax) (%% (r15,84480)) *)
  0xe8; 0x66; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6246)) *)
  0x49; 0x8d; 0xb7; 0x00; 0x84; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r15,33792)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7648)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x30; 0x1e; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,7728)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,720)) *)
  0x49; 0x8d; 0x87; 0x00; 0x4a; 0x01; 0x00;
                           (* LEA (% rax) (%% (r15,84480)) *)
  0xe8; 0x3b; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6203)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x48; 0x8d; 0x2c; 0x24;  (* LEA (% rbp) (%% (rsp,0)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x80; 0x0d; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,3456)) *)
  0x4c; 0x8d; 0xac; 0x24; 0xb0; 0x13; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,5040)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x20; 0x13; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,4896)) *)
  0xe8; 0x80; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2176)) *)
  0x48; 0x8d; 0xac; 0x24; 0x80; 0x0d; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,3456)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0xd0; 0x0b; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,3024)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x20; 0x13; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,4896)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x90; 0x12; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,4752)) *)
  0xe8; 0x5b; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2139)) *)
  0x48; 0x8d; 0xac; 0x24; 0xd0; 0x0b; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,3024)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x20; 0x0a; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,2592)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x90; 0x12; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,4752)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x00; 0x12; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,4608)) *)
  0xe8; 0x36; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2102)) *)
  0x48; 0x8d; 0xac; 0x24; 0x20; 0x0a; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,2592)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x70; 0x08; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,2160)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x00; 0x12; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,4608)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x70; 0x11; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,4464)) *)
  0xe8; 0x11; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2065)) *)
  0x48; 0x8d; 0xac; 0x24; 0x70; 0x08; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,2160)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,1728)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x70; 0x11; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,4464)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0xe0; 0x10; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,4320)) *)
  0xe8; 0xec; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 2028)) *)
  0x48; 0x8d; 0xac; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,1728)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,1296)) *)
  0x4c; 0x8d; 0xac; 0x24; 0xe0; 0x10; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,4320)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x50; 0x10; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,4176)) *)
  0xe8; 0xc7; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1991)) *)
  0x48; 0x8d; 0xac; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,1296)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,864)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x50; 0x10; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,4176)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0xc0; 0x0f; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,4032)) *)
  0xe8; 0xa2; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1954)) *)
  0x48; 0x8d; 0xac; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,864)) *)
  0x4c; 0x8d; 0xa4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% r12) (%% (rsp,432)) *)
  0x4c; 0x8d; 0xac; 0x24; 0xc0; 0x0f; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,4032)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x30; 0x0f; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,3888)) *)
  0xe8; 0x7d; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1917)) *)
  0x48; 0x8d; 0xac; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rbp) (%% (rsp,432)) *)
  0x4c; 0x8d; 0xac; 0x24; 0x30; 0x0f; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,3888)) *)
  0xe8; 0xa3; 0x0f; 0x00; 0x00;
                           (* CALL (Imm32 (word 4003)) *)
  0x48; 0x8b; 0xbc; 0x24; 0x40; 0x1e; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,7744))) *)
  0x48; 0x8b; 0x84; 0x24; 0x40; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7232))) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7240))) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x50; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7248))) *)
  0x48; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x58; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7256))) *)
  0x48; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x60; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7264))) *)
  0x48; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7272))) *)
  0x48; 0x89; 0x47; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x70; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7280))) *)
  0x48; 0x89; 0x47; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x78; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7288))) *)
  0x48; 0x89; 0x47; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7296))) *)
  0x48; 0x89; 0x47; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7376))) *)
  0x48; 0x89; 0x87; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,144))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7384))) *)
  0x48; 0x89; 0x87; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,152))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7392))) *)
  0x48; 0x89; 0x87; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,160))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7400))) *)
  0x48; 0x89; 0x87; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,168))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7408))) *)
  0x48; 0x89; 0x87; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,176))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xf8; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7416))) *)
  0x48; 0x89; 0x87; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,184))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x1d; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7424))) *)
  0x48; 0x89; 0x87; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,192))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x1d; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7432))) *)
  0x48; 0x89; 0x87; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,200))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x1d; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7440))) *)
  0x48; 0x89; 0x87; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,208))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x1c; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,7304))) *)
  0x48; 0x8b; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,7312))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x98; 0x1c; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,7320))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xa0; 0x1c; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,7328))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xa8; 0x1c; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,7336))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xb0; 0x1c; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,7344))) *)
  0x48; 0x8b; 0x9c; 0x24; 0xb8; 0x1c; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,7352))) *)
  0x48; 0x8b; 0xac; 0x24; 0xc0; 0x1c; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,7360))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xc8; 0x1c; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,7368))) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x48; 0xc1; 0xe1; 0x08;  (* SHL (% rcx) (Imm8 (word 8)) *)
  0x81; 0xe1; 0x00; 0x01; 0x00; 0x00;
                           (* AND (% ecx) (Imm32 (word 256)) *)
  0x48; 0x0f; 0xac; 0xd0; 0x01;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 1)) *)
  0x4c; 0x0f; 0xac; 0xc2; 0x01;
                           (* SHRD (% rdx) (% r8) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x49; 0x0f; 0xac; 0xdb; 0x01;
                           (* SHRD (% r11) (% rbx) (Imm8 (word 1)) *)
  0x48; 0x0f; 0xac; 0xeb; 0x01;
                           (* SHRD (% rbx) (% rbp) (Imm8 (word 1)) *)
  0x4c; 0x0f; 0xac; 0xe5; 0x01;
                           (* SHRD (% rbp) (% r12) (Imm8 (word 1)) *)
  0x49; 0xd1; 0xec;        (* SHR (% r12) (Imm8 (word 1)) *)
  0x49; 0x09; 0xcc;        (* OR (% r12) (% rcx) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x48; 0x09; 0xd1;        (* OR (% rcx) (% rdx) *)
  0x4c; 0x09; 0xc1;        (* OR (% rcx) (% r8) *)
  0x4c; 0x09; 0xc9;        (* OR (% rcx) (% r9) *)
  0x4c; 0x09; 0xd1;        (* OR (% rcx) (% r10) *)
  0x4c; 0x09; 0xd9;        (* OR (% rcx) (% r11) *)
  0x48; 0x09; 0xd9;        (* OR (% rcx) (% rbx) *)
  0x48; 0x09; 0xe9;        (* OR (% rcx) (% rbp) *)
  0x4c; 0x09; 0xe1;        (* OR (% rcx) (% r12) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0x8b; 0xb4; 0x24; 0x48; 0x1e; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,7752))) *)
  0x48; 0xf7; 0xd6;        (* NOT (% rsi) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xc8;        (* XOR (% rax) (% rcx) *)
  0x48; 0x89; 0x47; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% rax) *)
  0x48; 0x31; 0xca;        (* XOR (% rdx) (% rcx) *)
  0x48; 0x89; 0x57; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% rdx) *)
  0x49; 0x31; 0xc8;        (* XOR (% r8) (% rcx) *)
  0x4c; 0x89; 0x47; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% r8) *)
  0x49; 0x31; 0xc9;        (* XOR (% r9) (% rcx) *)
  0x4c; 0x89; 0x4f; 0x60;  (* MOV (Memop Quadword (%% (rdi,96))) (% r9) *)
  0x49; 0x31; 0xca;        (* XOR (% r10) (% rcx) *)
  0x4c; 0x89; 0x57; 0x68;  (* MOV (Memop Quadword (%% (rdi,104))) (% r10) *)
  0x49; 0x31; 0xcb;        (* XOR (% r11) (% rcx) *)
  0x4c; 0x89; 0x5f; 0x70;  (* MOV (Memop Quadword (%% (rdi,112))) (% r11) *)
  0x48; 0x31; 0xcb;        (* XOR (% rbx) (% rcx) *)
  0x48; 0x89; 0x5f; 0x78;  (* MOV (Memop Quadword (%% (rdi,120))) (% rbx) *)
  0x48; 0x31; 0xcd;        (* XOR (% rbp) (% rcx) *)
  0x48; 0x89; 0xaf; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,128))) (% rbp) *)
  0x81; 0xe1; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% ecx) (Imm32 (word 511)) *)
  0x49; 0x31; 0xcc;        (* XOR (% r12) (% rcx) *)
  0x4c; 0x89; 0xa7; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,136))) (% r12) *)
  0x48; 0x81; 0xc4; 0x58; 0x1e; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 7768)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xc3;                    (* RET *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x95; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,144)) *)
  0xe8; 0xbd; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16573)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb5; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,288)) *)
  0x49; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (r13,0)) *)
  0xe8; 0xa5; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16549)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0x5d; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13405)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x75; 0x48;  (* LEA (% rsi) (%% (rbp,72)) *)
  0x48; 0x8d; 0x95; 0xd8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,216)) *)
  0xe8; 0x70; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16496)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb5; 0x68; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,360)) *)
  0x49; 0x8d; 0x55; 0x48;  (* LEA (% rdx) (%% (r13,72)) *)
  0xe8; 0x58; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16472)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0xe8; 0xbf; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 15039)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0xfb; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13307)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xde; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13278)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x95; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,144)) *)
  0xe8; 0x4c; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16204)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb5; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,288)) *)
  0x49; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (r13,0)) *)
  0xe8; 0x34; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16180)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x91; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13201)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6432)) *)
  0xe8; 0x74; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13172)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,144)) *)
  0xe8; 0x86; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16262)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6720)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,288)) *)
  0x49; 0x8d; 0x16;        (* LEA (% rdx) (%% (r14,0)) *)
  0xe8; 0x6e; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16238)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0x26; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13094)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6720)) *)
  0xe8; 0x09; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13065)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0xe8; 0x9b; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14747)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0xe8; 0x86; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14726)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7008)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xed; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16109)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xd0; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16080)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0x75; 0x48;  (* LEA (% rsi) (%% (rbp,72)) *)
  0x48; 0x8d; 0x95; 0xd8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,216)) *)
  0xe8; 0x13; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15891)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7080)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7008)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x2b; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12587)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb5; 0x68; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,360)) *)
  0x49; 0x8d; 0x55; 0x48;  (* LEA (% rdx) (%% (r13,72)) *)
  0xe8; 0xde; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15838)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7152)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xf6; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12534)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7080)) *)
  0xe8; 0x1e; 0x32; 0x00; 0x00;
                           (* CALL (Imm32 (word 12830)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0x94; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6936)) *)
  0xe8; 0x01; 0x32; 0x00; 0x00;
                           (* CALL (Imm32 (word 12801)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x1b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7152)) *)
  0xe8; 0xe4; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12772)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xc7; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12743)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7008)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6864)) *)
  0xe8; 0xd5; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15829)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x8d; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12685)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7080)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6648)) *)
  0xe8; 0xf6; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15606)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0xd9; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15577)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x36; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12598)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6792)) *)
  0xe8; 0xc8; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14280)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7080)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x2f; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15663)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0xe7; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12519)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0xe8; 0x4f; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12367)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7008)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6864)) *)
  0xe8; 0x3b; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15419)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0x98; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12440)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6792)) *)
  0xe8; 0x7b; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12411)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0xe8; 0x2c; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15660)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x1d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7456)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x49; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12361)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0xe8; 0xdb; 0x36; 0x00; 0x00;
                           (* CALL (Imm32 (word 14043)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x42; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15426)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7080)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x80; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15232)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7240)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x98; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11928)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xc0; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12224)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0xa3; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12195)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x1d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7528)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x86; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12166)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7384)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7456)) *)
  0xe8; 0x69; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12137)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7312)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xd2; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 15058)) *)
  0xc3;                    (* RET *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x75; 0x48;  (* LEA (% rsi) (%% (rbp,72)) *)
  0x48; 0x8d; 0x95; 0xd8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,216)) *)
  0xe8; 0x5e; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15198)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb5; 0x68; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,360)) *)
  0x49; 0x8d; 0x55; 0x48;  (* LEA (% rdx) (%% (r13,72)) *)
  0xe8; 0x46; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15174)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7384)) *)
  0xe8; 0xad; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13741)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7456)) *)
  0xe8; 0xe9; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 12009)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7528)) *)
  0xe8; 0xcc; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11980)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x95; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,144)) *)
  0xe8; 0x3a; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14906)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb5; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,288)) *)
  0x49; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (r13,0)) *)
  0xe8; 0x22; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14882)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0x7f; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11903)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x62; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11874)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7384)) *)
  0xe8; 0x45; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11845)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0xe8; 0xd7; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13527)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0xe8; 0xc2; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13506)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x29; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14889)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0x0c; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14860)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x75; 0x48;  (* LEA (% rsi) (%% (rbp,72)) *)
  0x48; 0x8d; 0x95; 0xd8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,216)) *)
  0xe8; 0x4f; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14671)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x67; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11367)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb5; 0x68; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,360)) *)
  0x49; 0x8d; 0x55; 0x48;  (* LEA (% rdx) (%% (r13,72)) *)
  0xe8; 0x1a; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14618)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0x32; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11314)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6792)) *)
  0xe8; 0x5a; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11610)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6648)) *)
  0xe8; 0x3d; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11581)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6864)) *)
  0xe8; 0x20; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11552)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x03; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11523)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7240)) *)
  0xe8; 0x11; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14609)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7240)) *)
  0xe8; 0xf4; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14580)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0xac; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11436)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6432)) *)
  0xe8; 0x15; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14357)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xf8; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14328)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6792)) *)
  0xe8; 0x04; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13060)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7312)) *)
  0xe8; 0x6b; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14443)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7312)) *)
  0xe8; 0x4e; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14414)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x06; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11270)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xe9; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11241)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0xe8; 0x51; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11089)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7240)) *)
  0xe8; 0x3d; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14141)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7240)) *)
  0xe8; 0x20; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14112)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x7d; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11133)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x60; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11104)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x49; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (r12,0)) *)
  0x49; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r12,144)) *)
  0xe8; 0x72; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14194)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x49; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r12,288)) *)
  0x49; 0x8d; 0x16;        (* LEA (% rdx) (%% (r14,0)) *)
  0xe8; 0x5a; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14170)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6792)) *)
  0xe8; 0x12; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11026)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6648)) *)
  0xe8; 0xf5; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10997)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7008)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6936)) *)
  0xe8; 0x87; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12679)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7080)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0xe8; 0x72; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12658)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7152)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7008)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0xd9; 0x36; 0x00; 0x00;
                           (* CALL (Imm32 (word 14041)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7008)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7080)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xbc; 0x36; 0x00; 0x00;
                           (* CALL (Imm32 (word 14012)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7080)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7312)) *)
  0xe8; 0xfa; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13818)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7152)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0x12; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10514)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7312)) *)
  0xe8; 0xc0; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13760)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7008)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xd8; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10456)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6864)) *)
  0xe8; 0x00; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10752)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7080)) *)
  0xe8; 0xe3; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10723)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0xc6; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10694)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0xa9; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10665)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7152)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7008)) *)
  0xe8; 0xb7; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13751)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7384)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6792)) *)
  0xe8; 0x6f; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10607)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x52; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10578)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6864)) *)
  0xe8; 0xbb; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13499)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0x9e; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13470)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0xfb; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10491)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0xe8; 0x8d; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12173)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xf4; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13556)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xac; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10412)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0xe8; 0x14; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10260)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7152)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x1b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7008)) *)
  0xe8; 0x00; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13312)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0x5d; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10333)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0xe8; 0xc5; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10181)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6720)) *)
  0xe8; 0x2b; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10283)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x1d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7456)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0x0e; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10254)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6864)) *)
  0xe8; 0xa0; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11936)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x07; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13319)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x45; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13125)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7240)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x5d; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9821)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x85; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10117)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6432)) *)
  0xe8; 0x68; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10088)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x1d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7528)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0x4b; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10059)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7384)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7456)) *)
  0xe8; 0x2e; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10030)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7312)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x97; 0x32; 0x00; 0x00;
                           (* CALL (Imm32 (word 12951)) *)
  0xc3;                    (* RET *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x75; 0x48;  (* LEA (% rsi) (%% (rbp,72)) *)
  0x48; 0x8d; 0x95; 0xd8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,216)) *)
  0xe8; 0x23; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13091)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb5; 0x68; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,360)) *)
  0x49; 0x8d; 0x55; 0x48;  (* LEA (% rdx) (%% (r13,72)) *)
  0xe8; 0x0b; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13067)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7384)) *)
  0xe8; 0x72; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11634)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7456)) *)
  0xe8; 0xae; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9902)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x1d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7528)) *)
  0xe8; 0x91; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9873)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x95; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,144)) *)
  0xe8; 0xff; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12799)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb5; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,288)) *)
  0x49; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (r13,0)) *)
  0xe8; 0xe7; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12775)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0x44; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9796)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0x27; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9767)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7384)) *)
  0xe8; 0x0a; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9738)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0xe8; 0x9c; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11420)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0xe8; 0x87; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11399)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0xee; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12782)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0xd1; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12753)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x75; 0x48;  (* LEA (% rsi) (%% (rbp,72)) *)
  0x48; 0x8d; 0x95; 0xd8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,216)) *)
  0xe8; 0x14; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12564)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x2c; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9260)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb5; 0x68; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,360)) *)
  0x49; 0x8d; 0x55; 0x48;  (* LEA (% rdx) (%% (r13,72)) *)
  0xe8; 0xdf; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12511)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0xf7; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9207)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6792)) *)
  0xe8; 0x1f; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9503)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6648)) *)
  0xe8; 0x02; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9474)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6864)) *)
  0xe8; 0xe5; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9445)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0xc8; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9416)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7240)) *)
  0xe8; 0xd6; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12502)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7240)) *)
  0xe8; 0xb9; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12473)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6792)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x71; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9329)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6432)) *)
  0xe8; 0xda; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12250)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xbd; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12221)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6792)) *)
  0xe8; 0xc9; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10953)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7312)) *)
  0xe8; 0x30; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12336)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7312)) *)
  0xe8; 0x13; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12307)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0xcb; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9163)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xae; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9134)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0xe8; 0x16; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 8982)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7240)) *)
  0xe8; 0x02; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12034)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7240)) *)
  0xe8; 0xe5; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 12005)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x42; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9026)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6576)) *)
  0xe8; 0x25; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 8997)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6792)) *)
  0xe8; 0x08; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 8968)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6936)) *)
  0xe8; 0x9a; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10650)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0xe8; 0x85; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10629)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0xec; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 12012)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xcf; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11983)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7312)) *)
  0xe8; 0x0d; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11789)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0x25; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8485)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,7312)) *)
  0xe8; 0xd3; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11731)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xeb; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8427)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6936)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6864)) *)
  0xe8; 0x13; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8723)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6864)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6648)) *)
  0xe8; 0xf6; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8694)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0xd9; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8665)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0xbc; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8636)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6360)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xca; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11722)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6360)) *)
  0xe8; 0x31; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10289)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0xe8; 0xf2; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8434)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xde; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11486)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6432)) *)
  0xe8; 0x3b; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8507)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6864)) *)
  0xe8; 0xa4; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11428)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6288)) *)
  0xe8; 0x87; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11399)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7384)) *)
  0x48; 0x8d; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6792)) *)
  0xe8; 0xe4; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8420)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0xc7; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8391)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xd5; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11477)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0xe8; 0x3c; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10044)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xa3; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11427)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6720)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0xe1; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11233)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x48; 0x1c; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,7240)) *)
  0x48; 0x8d; 0x94; 0x24; 0x68; 0x19; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6504)) *)
  0xe8; 0xf9; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7929)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd8; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6360)) *)
  0xe8; 0x21; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8225)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6576)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x04; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8196)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,6216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf8; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6648)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x1a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6720)) *)
  0xe8; 0xe7; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8167)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd8; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7384)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x19; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6432)) *)
  0xe8; 0x4f; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8015)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x1c; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,7312)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,6288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,6216)) *)
  0xe8; 0x3b; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11067)) *)
  0xc3;                    (* RET *)
  0xc5; 0xfa; 0x6f; 0x02;  (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rdx,0))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0xc0; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (%_% xmm0) (Imm8 (word 1)) *)
  0xc5; 0x7d; 0xef; 0xb8; 0xe0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm15) (%_% ymm0) (Memop Word256 (%% (rax,224))) *)
  0xc5; 0x05; 0xfc; 0xb8; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm15) (%_% ymm15) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x7d; 0xef; 0xb0; 0xc0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm14) (%_% ymm0) (Memop Word256 (%% (rax,192))) *)
  0xc5; 0x0d; 0xfc; 0xb0; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm14) (%_% ymm14) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x7d; 0xef; 0xa8; 0xa0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm13) (%_% ymm0) (Memop Word256 (%% (rax,160))) *)
  0xc5; 0x15; 0xfc; 0xa8; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm13) (%_% ymm13) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x7d; 0xef; 0xa0; 0x80; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm12) (%_% ymm0) (Memop Word256 (%% (rax,128))) *)
  0xc5; 0x1d; 0xfc; 0xa0; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm12) (%_% ymm12) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x7d; 0xef; 0x58; 0x60;
                           (* VPXOR (%_% ymm11) (%_% ymm0) (Memop Word256 (%% (rax,96))) *)
  0xc5; 0x25; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm11) (%_% ymm11) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x7d; 0xef; 0x50; 0x40;
                           (* VPXOR (%_% ymm10) (%_% ymm0) (Memop Word256 (%% (rax,64))) *)
  0xc5; 0x2d; 0xfc; 0x90; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm10) (%_% ymm10) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x7d; 0xef; 0x48; 0x20;
                           (* VPXOR (%_% ymm9) (%_% ymm0) (Memop Word256 (%% (rax,32))) *)
  0xc5; 0x35; 0xfc; 0x88; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm9) (%_% ymm9) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x7d; 0xef; 0x00;  (* VPXOR (%_% ymm8) (%_% ymm0) (Memop Word256 (%% (rax,0))) *)
  0xc5; 0x3d; 0xfc; 0x80; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm8) (%_% ymm8) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xc5; 0xef; 0xff;  (* VPXOR (%_% ymm7) (%_% ymm7) (%_% ymm7) *)
  0xc5; 0xfa; 0x6f; 0x21;  (* VMOVDQU (%_% xmm4) (Memop Word128 (%% (rcx,0))) *)
  0xc4; 0xe3; 0x45; 0x38; 0xf4; 0x01;
                           (* VINSERTI128 (%_% ymm6) (%_% ymm7) (%_% xmm4) (Imm8 (word 1)) *)
  0xc5; 0xd9; 0xdb; 0xa8; 0x60; 0x01; 0x00; 0x00;
                           (* VPAND (%_% xmm5) (%_% xmm4) (Memop Word128 (%% (rax,352))) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6760))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x78; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6776))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6792))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x98; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6808))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6824))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0xb8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6840))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6888))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0xf8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6904))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6920))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6936))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6952))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x38; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6968))) (%_% xmm7) *)
  0xc5; 0xfa; 0x6f; 0x06;  (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,0))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc0;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc5; 0xf9; 0x6f; 0xd0;  (* VMOVDQA (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x10;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,16))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xc9;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm9) *)
  0xc5; 0xf9; 0x6f; 0xd9;  (* VMOVDQA (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x46; 0x20;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,32))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc2;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm10) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x30;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,48))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcb;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm11) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x46; 0x40;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,64))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc4;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm12) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x50;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,80))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcd;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm13) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x46; 0x60;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,96))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc6;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm14) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x70;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,112))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcf;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm15) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xe9; 0xeb; 0xd3;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6728))) (%_% xmm2) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,128))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc0;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc5; 0xf9; 0x6f; 0xd0;  (* VMOVDQA (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x90; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,144))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xc9;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm9) *)
  0xc5; 0xf9; 0x6f; 0xd9;  (* VMOVDQA (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,160))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc2;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm10) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xb0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,176))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcb;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm11) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,192))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc4;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm12) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xd0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,208))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcd;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm13) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,224))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc6;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm14) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xf0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,240))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcf;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm15) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xe9; 0xeb; 0xd3;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0x58; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6744))) (%_% xmm2) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,256))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc0;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc5; 0xf9; 0x6f; 0xd0;  (* VMOVDQA (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x10; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,272))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xc9;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm9) *)
  0xc5; 0xf9; 0x6f; 0xd9;  (* VMOVDQA (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,288))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc2;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm10) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x30; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,304))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcb;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm11) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,320))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc4;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm12) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x50; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,336))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcd;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm13) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,352))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc6;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm14) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x70; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,368))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcf;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm15) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xe9; 0xeb; 0xd3;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm3) *)
  0xc5; 0xe9; 0xef; 0xd4;  (* VPXOR (%_% xmm2) (%_% xmm2) (%_% xmm4) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6856))) (%_% xmm2) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,384))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc0;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc5; 0xf9; 0x6f; 0xd0;  (* VMOVDQA (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x90; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,400))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xc9;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm9) *)
  0xc5; 0xf9; 0x6f; 0xd9;  (* VMOVDQA (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,416))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc2;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm10) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xb0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,432))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcb;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm11) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,448))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc4;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm12) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xd0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,464))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcd;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm13) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,480))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc6;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm14) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xf0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,496))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcf;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm15) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xe9; 0xeb; 0xd3;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm3) *)
  0xc5; 0xe9; 0xef; 0xd5;  (* VPXOR (%_% xmm2) (%_% xmm2) (%_% xmm5) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0xd8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6872))) (%_% xmm2) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6728))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x58; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6744))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6760))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x78; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6776))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc4; 0xe2; 0x79; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6728))) (%_% xmm0) *)
  0xc4; 0xe2; 0x71; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x8c; 0x24; 0x58; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6744))) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6792))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x98; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6808))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6824))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0xb8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6840))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc4; 0xe2; 0x79; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x84; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6792))) (%_% xmm0) *)
  0xc4; 0xe2; 0x71; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x8c; 0x24; 0x98; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6808))) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6856))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0xd8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6872))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6888))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0xf8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6904))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc4; 0xe2; 0x79; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x84; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6856))) (%_% xmm0) *)
  0xc4; 0xe2; 0x71; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x8c; 0x24; 0xd8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6872))) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6920))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6936))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6952))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x38; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6968))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc4; 0xe2; 0x79; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x84; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6920))) (%_% xmm0) *)
  0xc4; 0xe2; 0x71; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x8c; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6936))) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6728))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6792))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6856))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6920))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc5; 0xfa; 0x7f; 0x47; 0x40;
                           (* VMOVDQU (Memop Word128 (%% (rdi,64))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,128))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xf0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,496))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x30; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,560))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xa0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,928))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xe0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,992))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x50; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1360))) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x90; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1424))) (%_% xmm3) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x58; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6744))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x98; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6808))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xd8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6872))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6936))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x00; 0x07; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1792))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x40; 0x07; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1856))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xb0; 0x08; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2224))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xf0; 0x08; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2288))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x60; 0x0a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2656))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xa0; 0x0a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2720))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x10; 0x0c; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,3088))) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x50; 0x0c; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,3152))) (%_% xmm3) *)
  0x48; 0x81; 0xc6; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rsi) (Imm32 (word 512)) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x4c; 0x8d; 0x8c; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* LEA (% r9) (%% (rsp,6728)) *)
  0xb9; 0x10; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 16)) *)
  0xc5; 0xfe; 0x6f; 0x06;  (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,0))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc0;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm8) *)
  0xc5; 0xfd; 0x6f; 0xd0;  (* VMOVDQA (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x4e; 0x20;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,32))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xc9;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm9) *)
  0xc5; 0xfd; 0x6f; 0xd9;  (* VMOVDQA (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x46; 0x40;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,64))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc2;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm10) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x4e; 0x60;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,96))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcb;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,128))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc4;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm12) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,160))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcd;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm13) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,192))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc6;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm14) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,224))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xed; 0xeb; 0xd3;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xed; 0xef; 0xd6;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm6) *)
  0xc4; 0xc1; 0x7e; 0x7f; 0x11;
                           (* VMOVDQU (Memop Word256 (%% (r9,0))) (%_% ymm2) *)
  0x48; 0x81; 0xc6; 0x00; 0x01; 0x00; 0x00;
                           (* ADD (% rsi) (Imm32 (word 256)) *)
  0x49; 0x83; 0xc1; 0x20;  (* ADD (% r9) (Imm8 (word 32)) *)
  0x83; 0xe9; 0x01;        (* SUB (% ecx) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x64; 0xff; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294967140)) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6728))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6760))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,6792))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,6824))) *)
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
  0xc4; 0xe2; 0x7d; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6728))) (%_% ymm0) *)
  0xc4; 0xe2; 0x75; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6760))) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6856))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6888))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,6920))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,6952))) *)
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
  0xc4; 0xe2; 0x7d; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6856))) (%_% ymm0) *)
  0xc4; 0xe2; 0x75; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6888))) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x48; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6984))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x68; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,7016))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x88; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,7048))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7080))) *)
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
  0xc4; 0xe2; 0x7d; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x48; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6984))) (%_% ymm0) *)
  0xc4; 0xe2; 0x75; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0x68; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7016))) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0xc8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,7112))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xe8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,7144))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x08; 0x1c; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,7176))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x28; 0x1c; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7208))) *)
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
  0xc4; 0xe2; 0x7d; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0xc8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7112))) (%_% ymm0) *)
  0xc4; 0xe2; 0x75; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xe8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7144))) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6728))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6856))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x48; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,6984))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xc8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7112))) *)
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
  0xc4; 0xe3; 0x7d; 0x39; 0x47; 0x48; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,72))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xb0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,432))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0xf8; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,504))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,864))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xa8; 0x03; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,936))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x10; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1296))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x58; 0x05; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1368))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6760))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6888))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x68; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,7016))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xe8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7144))) *)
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
  0xc5; 0xfa; 0x7f; 0x87; 0xc0; 0x06; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1728))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x08; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1800))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x70; 0x08; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2160))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0xb8; 0x08; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2232))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x20; 0x0a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2592))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x68; 0x0a; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2664))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xd0; 0x0b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,3024))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x18; 0x0c; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,3096))) (%_% ymm3) (Imm8 (word 1)) *)
  0x48; 0x83; 0xc7; 0x10;  (* ADD (% rdi) (Imm8 (word 16)) *)
  0x41; 0x83; 0xc3; 0x10;  (* ADD (% r11d) (Imm8 (word 16)) *)
  0x41; 0x83; 0xfb; 0x40;  (* CMP (% r11d) (Imm8 (word 64)) *)
  0x0f; 0x85; 0xbc; 0xfb; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966204)) *)
  0xc3;                    (* RET *)
  0xc5; 0xfa; 0x6f; 0x02;  (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rdx,0))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0xc0; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (%_% xmm0) (Imm8 (word 1)) *)
  0xc5; 0xfd; 0xdb; 0x88; 0x40; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm1) (%_% ymm0) (Memop Word256 (%% (rax,320))) *)
  0xc5; 0xf5; 0xef; 0x90; 0x40; 0x01; 0x00; 0x00;
                           (* VPXOR (%_% ymm2) (%_% ymm1) (Memop Word256 (%% (rax,320))) *)
  0xc5; 0xfd; 0xdb; 0x80; 0x20; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,288))) *)
  0xc5; 0xfd; 0xef; 0x18;  (* VPXOR (%_% ymm3) (%_% ymm0) (Memop Word256 (%% (rax,0))) *)
  0xc5; 0xe5; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xe5; 0xeb; 0xda;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6216))) (%_% ymm3) *)
  0xc5; 0xfd; 0xef; 0x58; 0x20;
                           (* VPXOR (%_% ymm3) (%_% ymm0) (Memop Word256 (%% (rax,32))) *)
  0xc5; 0xe5; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xe5; 0xeb; 0xda;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6248))) (%_% ymm3) *)
  0xc5; 0xfd; 0xef; 0x58; 0x40;
                           (* VPXOR (%_% ymm3) (%_% ymm0) (Memop Word256 (%% (rax,64))) *)
  0xc5; 0xe5; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xe5; 0xeb; 0xda;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x88; 0x18; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6280))) (%_% ymm3) *)
  0xc5; 0xfd; 0xef; 0x58; 0x60;
                           (* VPXOR (%_% ymm3) (%_% ymm0) (Memop Word256 (%% (rax,96))) *)
  0xc5; 0xe5; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xe5; 0xeb; 0xda;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xa8; 0x18; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6312))) (%_% ymm3) *)
  0xc5; 0xfd; 0xef; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm3) (%_% ymm0) (Memop Word256 (%% (rax,128))) *)
  0xc5; 0xe5; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xe5; 0xeb; 0xda;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xc8; 0x18; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6344))) (%_% ymm3) *)
  0xc5; 0xfd; 0xef; 0x98; 0xa0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm3) (%_% ymm0) (Memop Word256 (%% (rax,160))) *)
  0xc5; 0xe5; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xe5; 0xeb; 0xda;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xe8; 0x18; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6376))) (%_% ymm3) *)
  0xc5; 0xfd; 0xef; 0x98; 0xc0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm3) (%_% ymm0) (Memop Word256 (%% (rax,192))) *)
  0xc5; 0xe5; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xe5; 0xeb; 0xda;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x08; 0x19; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6408))) (%_% ymm3) *)
  0xc5; 0xfd; 0xef; 0x98; 0xe0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm3) (%_% ymm0) (Memop Word256 (%% (rax,224))) *)
  0xc5; 0xe5; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0xe5; 0xeb; 0xda;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x28; 0x19; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6440))) (%_% ymm3) *)
  0xc5; 0x7d; 0xef; 0xb8; 0xe0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm15) (%_% ymm0) (Memop Word256 (%% (rax,224))) *)
  0xc5; 0x05; 0xfc; 0xb8; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm15) (%_% ymm15) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x05; 0xeb; 0xf9;  (* VPOR (%_% ymm15) (%_% ymm15) (%_% ymm1) *)
  0xc5; 0x7d; 0xef; 0xb0; 0xc0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm14) (%_% ymm0) (Memop Word256 (%% (rax,192))) *)
  0xc5; 0x0d; 0xfc; 0xb0; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm14) (%_% ymm14) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x0d; 0xeb; 0xf1;  (* VPOR (%_% ymm14) (%_% ymm14) (%_% ymm1) *)
  0xc5; 0x7d; 0xef; 0xa8; 0xa0; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm13) (%_% ymm0) (Memop Word256 (%% (rax,160))) *)
  0xc5; 0x15; 0xfc; 0xa8; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm13) (%_% ymm13) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x15; 0xeb; 0xe9;  (* VPOR (%_% ymm13) (%_% ymm13) (%_% ymm1) *)
  0xc5; 0x7d; 0xef; 0xa0; 0x80; 0x00; 0x00; 0x00;
                           (* VPXOR (%_% ymm12) (%_% ymm0) (Memop Word256 (%% (rax,128))) *)
  0xc5; 0x1d; 0xfc; 0xa0; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm12) (%_% ymm12) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x1d; 0xeb; 0xe1;  (* VPOR (%_% ymm12) (%_% ymm12) (%_% ymm1) *)
  0xc5; 0x7d; 0xef; 0x58; 0x60;
                           (* VPXOR (%_% ymm11) (%_% ymm0) (Memop Word256 (%% (rax,96))) *)
  0xc5; 0x25; 0xfc; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm11) (%_% ymm11) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x25; 0xeb; 0xd9;  (* VPOR (%_% ymm11) (%_% ymm11) (%_% ymm1) *)
  0xc5; 0x7d; 0xef; 0x50; 0x40;
                           (* VPXOR (%_% ymm10) (%_% ymm0) (Memop Word256 (%% (rax,64))) *)
  0xc5; 0x2d; 0xfc; 0x90; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm10) (%_% ymm10) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x2d; 0xeb; 0xd1;  (* VPOR (%_% ymm10) (%_% ymm10) (%_% ymm1) *)
  0xc5; 0x7d; 0xef; 0x48; 0x20;
                           (* VPXOR (%_% ymm9) (%_% ymm0) (Memop Word256 (%% (rax,32))) *)
  0xc5; 0x35; 0xfc; 0x88; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm9) (%_% ymm9) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x35; 0xeb; 0xc9;  (* VPOR (%_% ymm9) (%_% ymm9) (%_% ymm1) *)
  0xc5; 0x7d; 0xef; 0x00;  (* VPXOR (%_% ymm8) (%_% ymm0) (Memop Word256 (%% (rax,0))) *)
  0xc5; 0x3d; 0xfc; 0x80; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDB (%_% ymm8) (%_% ymm8) (Memop Word256 (%% (rax,256))) *)
  0xc5; 0x3d; 0xeb; 0xc1;  (* VPOR (%_% ymm8) (%_% ymm8) (%_% ymm1) *)
  0xc5; 0xc5; 0xef; 0xff;  (* VPXOR (%_% ymm7) (%_% ymm7) (%_% ymm7) *)
  0xc5; 0xfa; 0x6f; 0x21;  (* VMOVDQU (%_% xmm4) (Memop Word128 (%% (rcx,0))) *)
  0xc4; 0xe3; 0x45; 0x38; 0xf4; 0x01;
                           (* VINSERTI128 (%_% ymm6) (%_% ymm7) (%_% xmm4) (Imm8 (word 1)) *)
  0xc5; 0xd9; 0xdb; 0xa8; 0x60; 0x01; 0x00; 0x00;
                           (* VPAND (%_% xmm5) (%_% xmm4) (Memop Word128 (%% (rax,352))) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6760))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x78; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6776))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6792))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x98; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6808))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6824))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0xb8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6840))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6888))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0xf8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6904))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6920))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6936))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6952))) (%_% xmm7) *)
  0xc5; 0xfa; 0x7f; 0xbc; 0x24; 0x38; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6968))) (%_% xmm7) *)
  0xc5; 0xfa; 0x6f; 0x06;  (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,0))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc0;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc5; 0xf9; 0x6f; 0xd0;  (* VMOVDQA (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x10;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,16))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xc9;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm9) *)
  0xc5; 0xf9; 0x6f; 0xd9;  (* VMOVDQA (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x46; 0x20;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,32))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc2;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm10) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x30;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,48))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcb;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm11) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x46; 0x40;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,64))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc4;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm12) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x50;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,80))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcd;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm13) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x46; 0x60;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,96))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc6;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm14) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x70;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,112))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcf;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm15) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,128))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6216))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x90; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,144))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6248))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,160))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x88; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6280))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xb0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,176))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0xa8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6312))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,192))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0xc8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6344))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xd0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,208))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0xe8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6376))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,224))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x08; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6408))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xf0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,240))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0x28; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6440))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xe9; 0xeb; 0xd3;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6728))) (%_% xmm2) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,256))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc0;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc5; 0xf9; 0x6f; 0xd0;  (* VMOVDQA (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x10; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,272))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xc9;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm9) *)
  0xc5; 0xf9; 0x6f; 0xd9;  (* VMOVDQA (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,288))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc2;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm10) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x30; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,304))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcb;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm11) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,320))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc4;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm12) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x50; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,336))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcd;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm13) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,352))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc6;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm14) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x70; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,368))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcf;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm15) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,384))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6216))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x90; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,400))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6248))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,416))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x88; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6280))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xb0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,432))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0xa8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6312))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,448))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0xc8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6344))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xd0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,464))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0xe8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6376))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,480))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x08; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6408))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xf0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,496))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0x28; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6440))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xe9; 0xeb; 0xd3;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0x58; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6744))) (%_% xmm2) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,512))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc0;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc5; 0xf9; 0x6f; 0xd0;  (* VMOVDQA (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x10; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,528))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xc9;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm9) *)
  0xc5; 0xf9; 0x6f; 0xd9;  (* VMOVDQA (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,544))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc2;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm10) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x30; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,560))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcb;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm11) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,576))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc4;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm12) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x50; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,592))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcd;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm13) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x60; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,608))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc6;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm14) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x70; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,624))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcf;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm15) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,640))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6216))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x90; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,656))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6248))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,672))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x88; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6280))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xb0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,688))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0xa8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6312))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xc0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,704))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0xc8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6344))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xd0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,720))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0xe8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6376))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xe0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,736))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x08; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6408))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xf0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,752))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0x28; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6440))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xe9; 0xeb; 0xd3;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm3) *)
  0xc5; 0xe9; 0xef; 0xd4;  (* VPXOR (%_% xmm2) (%_% xmm2) (%_% xmm4) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6856))) (%_% xmm2) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,768))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc0;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc5; 0xf9; 0x6f; 0xd0;  (* VMOVDQA (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x10; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,784))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xc9;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm9) *)
  0xc5; 0xf9; 0x6f; 0xd9;  (* VMOVDQA (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x20; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,800))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc2;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm10) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x30; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,816))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcb;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm11) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x40; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,832))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc4;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm12) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x50; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,848))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcd;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm13) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,864))) *)
  0xc4; 0xc2; 0x79; 0x00; 0xc6;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (%_% xmm14) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x70; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,880))) *)
  0xc4; 0xc2; 0x71; 0x00; 0xcf;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (%_% xmm15) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0x80; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,896))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6216))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x90; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,912))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6248))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xa0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,928))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x88; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6280))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xb0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,944))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0xa8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6312))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,960))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0xc8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6344))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xd0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,976))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0xe8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6376))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xfa; 0x6f; 0x86; 0xe0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsi,992))) *)
  0xc4; 0xe2; 0x79; 0x00; 0x84; 0x24; 0x08; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rsp,6408))) *)
  0xc5; 0xe9; 0xeb; 0xd0;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm0) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xf0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,1008))) *)
  0xc4; 0xe2; 0x71; 0x00; 0x8c; 0x24; 0x28; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rsp,6440))) *)
  0xc5; 0xe1; 0xeb; 0xd9;  (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm1) *)
  0xc5; 0xe9; 0xeb; 0xd3;  (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm3) *)
  0xc5; 0xe9; 0xef; 0xd5;  (* VPXOR (%_% xmm2) (%_% xmm2) (%_% xmm5) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0xd8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6872))) (%_% xmm2) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6728))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x58; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6744))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6760))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x78; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6776))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc4; 0xe2; 0x79; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6728))) (%_% xmm0) *)
  0xc4; 0xe2; 0x71; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x8c; 0x24; 0x58; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6744))) (%_% xmm1) *)
  0xc4; 0xe2; 0x69; 0x00; 0x90; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm2) (%_% xmm2) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6760))) (%_% xmm2) *)
  0xc4; 0xe2; 0x61; 0x00; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm3) (%_% xmm3) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x9c; 0x24; 0x78; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6776))) (%_% xmm3) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6792))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x98; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6808))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6824))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0xb8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6840))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc4; 0xe2; 0x79; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x84; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6792))) (%_% xmm0) *)
  0xc4; 0xe2; 0x71; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x8c; 0x24; 0x98; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6808))) (%_% xmm1) *)
  0xc4; 0xe2; 0x69; 0x00; 0x90; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm2) (%_% xmm2) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6824))) (%_% xmm2) *)
  0xc4; 0xe2; 0x61; 0x00; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm3) (%_% xmm3) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x9c; 0x24; 0xb8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6840))) (%_% xmm3) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6856))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0xd8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6872))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6888))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0xf8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6904))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc4; 0xe2; 0x79; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x84; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6856))) (%_% xmm0) *)
  0xc4; 0xe2; 0x71; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x8c; 0x24; 0xd8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6872))) (%_% xmm1) *)
  0xc4; 0xe2; 0x69; 0x00; 0x90; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm2) (%_% xmm2) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6888))) (%_% xmm2) *)
  0xc4; 0xe2; 0x61; 0x00; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm3) (%_% xmm3) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x9c; 0x24; 0xf8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6904))) (%_% xmm3) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6920))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6936))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6952))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x38; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6968))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc4; 0xe2; 0x79; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm0) (%_% xmm0) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x84; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6920))) (%_% xmm0) *)
  0xc4; 0xe2; 0x71; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm1) (%_% xmm1) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x8c; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6936))) (%_% xmm1) *)
  0xc4; 0xe2; 0x69; 0x00; 0x90; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm2) (%_% xmm2) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x94; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6952))) (%_% xmm2) *)
  0xc4; 0xe2; 0x61; 0x00; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% xmm3) (%_% xmm3) (Memop Word128 (%% (rax,384))) *)
  0xc5; 0xfa; 0x7f; 0x9c; 0x24; 0x38; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rsp,6968))) (%_% xmm3) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6728))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6792))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6856))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6920))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc5; 0xfa; 0x7f; 0x47; 0x40;
                           (* VMOVDQU (Memop Word128 (%% (rdi,64))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,128))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xd0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,208))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x10; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,272))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,352))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,416))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xf0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,496))) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x30; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,560))) (%_% xmm3) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x58; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6744))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0x98; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6808))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xd8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6872))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x18; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6936))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,640))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x87; 0xc0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,704))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x10; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,784))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x50; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,848))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xa0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,928))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xe0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,992))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x30; 0x04; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1072))) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x70; 0x04; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1136))) (%_% xmm3) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6760))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6824))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6888))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6952))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc5; 0xfa; 0x7f; 0x87; 0xc0; 0x04; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1216))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x00; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1280))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x50; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1360))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x90; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1424))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xe0; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1504))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x20; 0x06; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1568))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x70; 0x06; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1648))) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xb0; 0x06; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1712))) (%_% xmm3) *)
  0xc5; 0xfa; 0x6f; 0x84; 0x24; 0x78; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rsp,6776))) *)
  0xc5; 0xfa; 0x6f; 0x8c; 0x24; 0xb8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsp,6840))) *)
  0xc5; 0xfa; 0x6f; 0x94; 0x24; 0xf8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsp,6904))) *)
  0xc5; 0xfa; 0x6f; 0x9c; 0x24; 0x38; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsp,6968))) *)
  0xc5; 0xf9; 0x70; 0xe1; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm1) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xe8; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm0) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x79; 0x02; 0xc4; 0xaa;
                           (* VPBLENDD (%_% xmm0) (%_% xmm0) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% xmm1) (%_% xmm5) (%_% xmm1) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x70; 0xe3; 0xb1;
                           (* VPSHUFD (%_% xmm4) (%_% xmm3) (Imm8 (word 177)) *)
  0xc5; 0xf9; 0x70; 0xea; 0xb1;
                           (* VPSHUFD (%_% xmm5) (%_% xmm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x69; 0x02; 0xd4; 0xaa;
                           (* VPBLENDD (%_% xmm2) (%_% xmm2) (%_% xmm4) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x51; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% xmm3) (%_% xmm5) (%_% xmm3) (Imm8 (word 170)) *)
  0xc5; 0xf9; 0x6c; 0xe2;  (* VPUNPCKLQDQ (%_% xmm4) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf9; 0x6d; 0xd2;  (* VPUNPCKHQDQ (%_% xmm2) (%_% xmm0) (%_% xmm2) *)
  0xc5; 0xf1; 0x6c; 0xeb;  (* VPUNPCKLQDQ (%_% xmm5) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf1; 0x6d; 0xdb;  (* VPUNPCKHQDQ (%_% xmm3) (%_% xmm1) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xc4;  (* VMOVDQA (%_% xmm0) (%_% xmm4) *)
  0xc5; 0xf9; 0x6f; 0xcd;  (* VMOVDQA (%_% xmm1) (%_% xmm5) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x00; 0x07; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1792))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x87; 0x40; 0x07; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1856))) (%_% xmm0) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x90; 0x07; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1936))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xd0; 0x07; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2000))) (%_% xmm1) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x20; 0x08; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2080))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x60; 0x08; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2144))) (%_% xmm2) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xb0; 0x08; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2224))) (%_% xmm3) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xf0; 0x08; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2288))) (%_% xmm3) *)
  0x48; 0x81; 0xc6; 0x00; 0x04; 0x00; 0x00;
                           (* ADD (% rsi) (Imm32 (word 1024)) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x4c; 0x8d; 0x8c; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* LEA (% r9) (%% (rsp,6728)) *)
  0xb9; 0x10; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 16)) *)
  0xc5; 0xfe; 0x6f; 0x06;  (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,0))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc0;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm8) *)
  0xc5; 0xfd; 0x6f; 0xd0;  (* VMOVDQA (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x4e; 0x20;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,32))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xc9;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm9) *)
  0xc5; 0xfd; 0x6f; 0xd9;  (* VMOVDQA (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x46; 0x40;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,64))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc2;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm10) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x4e; 0x60;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,96))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcb;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,128))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc4;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm12) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,160))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcd;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm13) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,192))) *)
  0xc4; 0xc2; 0x7d; 0x00; 0xc6;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (%_% ymm14) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,224))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,256))) *)
  0xc4; 0xe2; 0x7d; 0x00; 0x84; 0x24; 0x48; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rsp,6216))) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,288))) *)
  0xc4; 0xe2; 0x75; 0x00; 0x8c; 0x24; 0x68; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rsp,6248))) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,320))) *)
  0xc4; 0xe2; 0x7d; 0x00; 0x84; 0x24; 0x88; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rsp,6280))) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,352))) *)
  0xc4; 0xe2; 0x75; 0x00; 0x8c; 0x24; 0xa8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rsp,6312))) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x86; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,384))) *)
  0xc4; 0xe2; 0x7d; 0x00; 0x84; 0x24; 0xc8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rsp,6344))) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,416))) *)
  0xc4; 0xe2; 0x75; 0x00; 0x8c; 0x24; 0xe8; 0x18; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rsp,6376))) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfe; 0x6f; 0x86; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsi,448))) *)
  0xc4; 0xe2; 0x7d; 0x00; 0x84; 0x24; 0x08; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rsp,6408))) *)
  0xc5; 0xed; 0xeb; 0xd0;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfe; 0x6f; 0x8e; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,480))) *)
  0xc4; 0xe2; 0x75; 0x00; 0x8c; 0x24; 0x28; 0x19; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rsp,6440))) *)
  0xc5; 0xe5; 0xeb; 0xd9;  (* VPOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xed; 0xeb; 0xd3;  (* VPOR (%_% ymm2) (%_% ymm2) (%_% ymm3) *)
  0xc5; 0xed; 0xef; 0xd6;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm6) *)
  0xc4; 0xc1; 0x7e; 0x7f; 0x11;
                           (* VMOVDQU (Memop Word256 (%% (r9,0))) (%_% ymm2) *)
  0x48; 0x81; 0xc6; 0x00; 0x02; 0x00; 0x00;
                           (* ADD (% rsi) (Imm32 (word 512)) *)
  0x49; 0x83; 0xc1; 0x20;  (* ADD (% r9) (Imm8 (word 32)) *)
  0x83; 0xe9; 0x01;        (* SUB (% ecx) (Imm8 (word 1)) *)
  0x0f; 0x85; 0xb4; 0xfe; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966964)) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6728))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6760))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,6792))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,6824))) *)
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
  0xc4; 0xe2; 0x7d; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6728))) (%_% ymm0) *)
  0xc4; 0xe2; 0x75; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6760))) (%_% ymm1) *)
  0xc4; 0xe2; 0x6d; 0x00; 0x90; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6792))) (%_% ymm2) *)
  0xc4; 0xe2; 0x65; 0x00; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6824))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6856))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6888))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,6920))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,6952))) *)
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
  0xc4; 0xe2; 0x7d; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6856))) (%_% ymm0) *)
  0xc4; 0xe2; 0x75; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6888))) (%_% ymm1) *)
  0xc4; 0xe2; 0x6d; 0x00; 0x90; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6920))) (%_% ymm2) *)
  0xc4; 0xe2; 0x65; 0x00; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6952))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x48; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6984))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x68; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,7016))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x88; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,7048))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7080))) *)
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
  0xc4; 0xe2; 0x7d; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x48; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,6984))) (%_% ymm0) *)
  0xc4; 0xe2; 0x75; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0x68; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7016))) (%_% ymm1) *)
  0xc4; 0xe2; 0x6d; 0x00; 0x90; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0x88; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7048))) (%_% ymm2) *)
  0xc4; 0xe2; 0x65; 0x00; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7080))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0xc8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,7112))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xe8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,7144))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x08; 0x1c; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,7176))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x28; 0x1c; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7208))) *)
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
  0xc4; 0xe2; 0x7d; 0x00; 0x80; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0xc8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7112))) (%_% ymm0) *)
  0xc4; 0xe2; 0x75; 0x00; 0x88; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xe8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7144))) (%_% ymm1) *)
  0xc4; 0xe2; 0x6d; 0x00; 0x90; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0x08; 0x1c; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7176))) (%_% ymm2) *)
  0xc4; 0xe2; 0x65; 0x00; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rax,384))) *)
  0xc5; 0xfe; 0x7f; 0x9c; 0x24; 0x28; 0x1c; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,7208))) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x48; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6728))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xc8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6856))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x48; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,6984))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xc8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7112))) *)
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
  0xc4; 0xe3; 0x7d; 0x39; 0x47; 0x48; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,72))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x90; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,144))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0xd8; 0x00; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,216))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,288))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x68; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,360))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xb0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,432))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xf8; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,504))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x68; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6760))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xe8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6888))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x68; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,7016))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0xe8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7144))) *)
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
  0xc5; 0xfa; 0x7f; 0x87; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,576))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x88; 0x02; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,648))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xd0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,720))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x18; 0x03; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,792))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,864))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xa8; 0x03; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,936))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xf0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1008))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x38; 0x04; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1080))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0x88; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6792))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x08; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6920))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x88; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,7048))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x08; 0x1c; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7176))) *)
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
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0xc8; 0x04; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1224))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x10; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1296))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x58; 0x05; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1368))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xa0; 0x05; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1440))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xe8; 0x05; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1512))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x30; 0x06; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1584))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x78; 0x06; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1656))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x84; 0x24; 0xa8; 0x1a; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,6824))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x28; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,6952))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0xa8; 0x1b; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,7080))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x28; 0x1c; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,7208))) *)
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
  0xc5; 0xfa; 0x7f; 0x87; 0xc0; 0x06; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1728))) (%_% xmm0) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x08; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1800))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x50; 0x07; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1872))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x98; 0x07; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1944))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xe0; 0x07; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2016))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x28; 0x08; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2088))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x70; 0x08; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,2160))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xb8; 0x08; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,2232))) (%_% ymm3) (Imm8 (word 1)) *)
  0x48; 0x83; 0xc7; 0x10;  (* ADD (% rdi) (Imm8 (word 16)) *)
  0x41; 0x83; 0xc3; 0x10;  (* ADD (% r11d) (Imm8 (word 16)) *)
  0x41; 0x83; 0xfb; 0x40;  (* CMP (% r11d) (Imm8 (word 64)) *)
  0x0f; 0x85; 0x1c; 0xf9; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294965532)) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x8b; 0x56; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x8b; 0x5e; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x8b; 0x66; 0x30;  (* MOV (% r12) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x8b; 0x5e; 0x38;  (* MOV (% rbx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x8b; 0x76; 0x40;  (* MOV (% rsi) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x0f; 0xba; 0xe6; 0x08;
                           (* BT (% rsi) (Imm8 (word 8)) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x4d; 0x11; 0xc9;        (* ADC (% r9) (% r9) *)
  0x4d; 0x11; 0xd2;        (* ADC (% r10) (% r10) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x4d; 0x11; 0xe4;        (* ADC (% r12) (% r12) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x48; 0x11; 0xf6;        (* ADC (% rsi) (% rsi) *)
  0x48; 0x81; 0xe6; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rsi) (Imm32 (word 511)) *)
  0x48; 0x2b; 0x02;        (* SUB (% rax) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0x1b; 0x4a; 0x08;  (* SBB (% rcx) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x1b; 0x42; 0x10;  (* SBB (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x1b; 0x4a; 0x18;  (* SBB (% r9) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x1b; 0x52; 0x20;  (* SBB (% r10) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x1b; 0x5a; 0x28;  (* SBB (% r11) (Memop Quadword (%% (rdx,40))) *)
  0x4c; 0x1b; 0x62; 0x30;  (* SBB (% r12) (Memop Quadword (%% (rdx,48))) *)
  0x48; 0x1b; 0x5a; 0x38;  (* SBB (% rbx) (Memop Quadword (%% (rdx,56))) *)
  0x48; 0x1b; 0x72; 0x40;  (* SBB (% rsi) (Memop Quadword (%% (rdx,64))) *)
  0x48; 0x83; 0xd8; 0x00;  (* SBB (% rax) (Imm8 (word 0)) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x67; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r12) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x5f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% rbx) *)
  0x48; 0x83; 0xde; 0x00;  (* SBB (% rsi) (Imm8 (word 0)) *)
  0x48; 0x81; 0xe6; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rsi) (Imm32 (word 511)) *)
  0x48; 0x89; 0x77; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rsi) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x46; 0x40;  (* MOV (% rax) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x48; 0xc1; 0xe9; 0x07;  (* SHR (% rcx) (Imm8 (word 7)) *)
  0x4c; 0x8b; 0x46; 0x38;  (* MOV (% r8) (Memop Quadword (%% (rsi,56))) *)
  0x4c; 0x0f; 0xa4; 0xc0; 0x02;
                           (* SHLD (% rax) (% r8) (Imm8 (word 2)) *)
  0x48; 0x25; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rax) (Imm32 (word 511)) *)
  0x48; 0x89; 0x47; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rax) *)
  0x48; 0x8b; 0x56; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0x49; 0x0f; 0xa4; 0xd0; 0x02;
                           (* SHLD (% r8) (% rdx) (Imm8 (word 2)) *)
  0x4c; 0x89; 0x47; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x28;  (* MOV (% r8) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x0f; 0xa4; 0xc2; 0x02;
                           (* SHLD (% rdx) (% r8) (Imm8 (word 2)) *)
  0x48; 0x89; 0x57; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x49; 0x0f; 0xa4; 0xd0; 0x02;
                           (* SHLD (% r8) (% rdx) (Imm8 (word 2)) *)
  0x4c; 0x89; 0x47; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x0f; 0xa4; 0xc2; 0x02;
                           (* SHLD (% rdx) (% r8) (Imm8 (word 2)) *)
  0x48; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rdx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x49; 0x0f; 0xa4; 0xd0; 0x02;
                           (* SHLD (% r8) (% rdx) (Imm8 (word 2)) *)
  0x4c; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x08;  (* MOV (% r8) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x0f; 0xa4; 0xc2; 0x02;
                           (* SHLD (% rdx) (% r8) (Imm8 (word 2)) *)
  0x48; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rdx) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0x49; 0x0f; 0xa4; 0xd0; 0x02;
                           (* SHLD (% r8) (% rdx) (Imm8 (word 2)) *)
  0x4c; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r8) *)
  0x48; 0xc1; 0xe2; 0x02;  (* SHL (% rdx) (Imm8 (word 2)) *)
  0x48; 0x09; 0xca;        (* OR (% rdx) (% rcx) *)
  0x48; 0x89; 0x17;        (* MOV (Memop Quadword (%% (rdi,0))) (% rdx) *)
  0xc3;                    (* RET *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x40;  (* SUB (% rsp) (Imm8 (word 64)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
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
  0xc4; 0x62; 0xe3; 0xf6; 0x46; 0x38;
                           (* MULX4 (% r8,% rbx) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x49; 0x11; 0xdf;        (* ADC (% r15) (% rbx) *)
  0x49; 0x11; 0xe8;        (* ADC (% r8) (% rbp) *)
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
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x38;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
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
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x38;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x49; 0x11; 0xea;        (* ADC (% r10) (% rbp) *)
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
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x38;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0x49; 0x11; 0xeb;        (* ADC (% r11) (% rbp) *)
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
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x38;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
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
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x38;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x49; 0x11; 0xed;        (* ADC (% r13) (% rbp) *)
  0x48; 0x8b; 0x51; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rcx,48))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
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
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x76; 0x38;
                           (* MULX4 (% r14,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x49; 0x11; 0xee;        (* ADC (% r14) (% rbp) *)
  0x48; 0x8b; 0x51; 0x38;  (* MOV (% rdx) (Memop Quadword (%% (rcx,56))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0x4c; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r15) *)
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
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x7e; 0x38;
                           (* MULX4 (% r15,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% r15) (% rbp) *)
  0x49; 0x11; 0xef;        (* ADC (% r15) (% rbp) *)
  0x48; 0x8b; 0x56; 0x40;  (* MOV (% rdx) (Memop Quadword (%% (rsi,64))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x19;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rcx,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x59; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rcx,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x59; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rcx,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x59; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rcx,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x59; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rcx,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x59; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rcx,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x59; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rcx,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x59; 0x38;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rcx,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% rbx) (% rbp) *)
  0x48; 0x11; 0xdd;        (* ADC (% rbp) (% rbx) *)
  0x48; 0x8b; 0x51; 0x40;  (* MOV (% rdx) (Memop Quadword (%% (rcx,64))) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x30;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x38;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% rbp) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x40;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,64))) *)
  0x48; 0x11; 0xc5;        (* ADC (% rbp) (% rax) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0x25; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rax) (Imm32 (word 511)) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x09;
                           (* SHRD (% r8) (% r9) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x09;
                           (* SHRD (% r9) (% r10) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x09;
                           (* SHRD (% r10) (% r11) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xe3; 0x09;
                           (* SHRD (% r11) (% r12) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xec; 0x09;
                           (* SHRD (% r12) (% r13) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xf5; 0x09;
                           (* SHRD (% r13) (% r14) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xfe; 0x09;
                           (* SHRD (% r14) (% r15) (Imm8 (word 9)) *)
  0x49; 0x0f; 0xac; 0xef; 0x09;
                           (* SHRD (% r15) (% rbp) (Imm8 (word 9)) *)
  0x48; 0xc1; 0xed; 0x09;  (* SHR (% rbp) (Imm8 (word 9)) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0xf9;                    (* STCF *)
  0x4c; 0x13; 0x04; 0x24;  (* ADC (% r8) (Memop Quadword (%% (rsp,0))) *)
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
  0x48; 0x81; 0xd5; 0x00; 0xfe; 0xff; 0xff;
                           (* ADC (% rbp) (Imm32 (word 4294966784)) *)
  0xf5;                    (* CMC *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r14) *)
  0x49; 0x83; 0xdf; 0x00;  (* SBB (% r15) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x7f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r15) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x48; 0x81; 0xe5; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rbp) (Imm32 (word 511)) *)
  0x48; 0x89; 0x6f; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rbp) *)
  0x48; 0x83; 0xc4; 0x40;  (* ADD (% rsp) (Imm8 (word 64)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0xc3;                    (* RET *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x40;  (* SUB (% rsp) (Imm8 (word 64)) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xb3; 0xf6; 0x46; 0x08;
                           (* MULX4 (% rax,% r9) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0xc4; 0xe2; 0xab; 0xf6; 0x4e; 0x10;
                           (* MULX4 (% rcx,% r10) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0xc4; 0xe2; 0xa3; 0xf6; 0x46; 0x18;
                           (* MULX4 (% rax,% r11) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd9;
                           (* ADCX (% r11) (% rcx) *)
  0xc4; 0xe2; 0x9b; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% r12) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xc4; 0xe2; 0x93; 0xf6; 0x46; 0x28;
                           (* MULX4 (% rax,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADCX (% r13) (% rcx) *)
  0xc4; 0xe2; 0x8b; 0xf6; 0x4e; 0x30;
                           (* MULX4 (% rcx,% r14) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xc4; 0x62; 0x83; 0xf6; 0x46; 0x38;
                           (* MULX4 (% r8,% r15) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADCX (% r15) (% rcx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADCX (% r8) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x10;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe1;
                           (* ADOX (% r12) (% rcx) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x30;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x38;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x28;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADCX (% r10) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0x4c; 0x89; 0x74; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x30;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x38;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x48; 0x8b; 0x56; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rsi,48))) *)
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
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0x4c; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r15) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x30;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x38;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd9;
                           (* ADOX (% r11) (% rcx) *)
  0x48; 0x8b; 0x56; 0x38;  (* MOV (% rdx) (Memop Quadword (%% (rsi,56))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe1;
                           (* ADOX (% r12) (% rcx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x28;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x76; 0x30;
                           (* MULX4 (% r14,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADOX (% r14) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf5;
                           (* ADCX (% r14) (% rbp) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc2;
                           (* ADOX (% rax) (% rdx) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x38;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,56))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% rax) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% rax) (% rcx) *)
  0x48; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rax) *)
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
  0xc4; 0xe2; 0xeb; 0xf6; 0xca;
                           (* MULX4 (% rcx,% rdx) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe2;
                           (* ADOX (% r12) (% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0x48; 0x8b; 0x56; 0x38;  (* MOV (% rdx) (Memop Quadword (%% (rsi,56))) *)
  0xc4; 0x62; 0xeb; 0xf6; 0xfa;
                           (* MULX4 (% r15,% rdx) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf2;
                           (* ADOX (% r14) (% rdx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADOX (% r15) (% rbp) *)
  0x48; 0x8b; 0x56; 0x40;  (* MOV (% rdx) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xed;  (* IMUL (% rbp) (% rbp) *)
  0x48; 0x01; 0xd2;        (* ADD (% rdx) (% rdx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x08;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x10;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd9;
                           (* ADOX (% r11) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe1;
                           (* ADOX (% r12) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x30;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,48))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x38;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% rbp) (% rcx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0x25; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rax) (Imm32 (word 511)) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x09;
                           (* SHRD (% r8) (% r9) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x09;
                           (* SHRD (% r9) (% r10) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x09;
                           (* SHRD (% r10) (% r11) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xe3; 0x09;
                           (* SHRD (% r11) (% r12) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xec; 0x09;
                           (* SHRD (% r12) (% r13) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xf5; 0x09;
                           (* SHRD (% r13) (% r14) (Imm8 (word 9)) *)
  0x4d; 0x0f; 0xac; 0xfe; 0x09;
                           (* SHRD (% r14) (% r15) (Imm8 (word 9)) *)
  0x49; 0x0f; 0xac; 0xef; 0x09;
                           (* SHRD (% r15) (% rbp) (Imm8 (word 9)) *)
  0x48; 0xc1; 0xed; 0x09;  (* SHR (% rbp) (Imm8 (word 9)) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0xf9;                    (* STCF *)
  0x4c; 0x13; 0x04; 0x24;  (* ADC (% r8) (Memop Quadword (%% (rsp,0))) *)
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
  0x48; 0x81; 0xd5; 0x00; 0xfe; 0xff; 0xff;
                           (* ADC (% rbp) (Imm32 (word 4294966784)) *)
  0xf5;                    (* CMC *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r14) *)
  0x49; 0x83; 0xdf; 0x00;  (* SBB (% r15) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x7f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r15) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x48; 0x81; 0xe5; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rbp) (Imm32 (word 511)) *)
  0x48; 0x89; 0x6f; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rbp) *)
  0x48; 0x83; 0xc4; 0x40;  (* ADD (% rsp) (Imm8 (word 64)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0xf9;                    (* STCF *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x13; 0x02;        (* ADC (% rax) (Memop Quadword (%% (rdx,0))) *)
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
  0x4c; 0x8b; 0x66; 0x30;  (* MOV (% r12) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x13; 0x62; 0x30;  (* ADC (% r12) (Memop Quadword (%% (rdx,48))) *)
  0x48; 0x8b; 0x5e; 0x38;  (* MOV (% rbx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x13; 0x5a; 0x38;  (* ADC (% rbx) (Memop Quadword (%% (rdx,56))) *)
  0x48; 0x8b; 0x76; 0x40;  (* MOV (% rsi) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x13; 0x72; 0x40;  (* ADC (% rsi) (Memop Quadword (%% (rdx,64))) *)
  0x48; 0xc7; 0xc2; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 512)) *)
  0x48; 0x21; 0xf2;        (* AND (% rdx) (% rsi) *)
  0x48; 0x81; 0xfa; 0x00; 0x02; 0x00; 0x00;
                           (* CMP (% rdx) (Imm32 (word 512)) *)
  0x48; 0x83; 0xd8; 0x00;  (* SBB (% rax) (Imm8 (word 0)) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x67; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r12) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x5f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% rbx) *)
  0x48; 0x19; 0xd6;        (* SBB (% rsi) (% rdx) *)
  0x48; 0x89; 0x77; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rsi) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x41; 0x54;              (* PUSH (% r12) *)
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
  0x4c; 0x8b; 0x66; 0x30;  (* MOV (% r12) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x1b; 0x62; 0x30;  (* SBB (% r12) (Memop Quadword (%% (rdx,48))) *)
  0x48; 0x8b; 0x5e; 0x38;  (* MOV (% rbx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x1b; 0x5a; 0x38;  (* SBB (% rbx) (Memop Quadword (%% (rdx,56))) *)
  0x48; 0x8b; 0x76; 0x40;  (* MOV (% rsi) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x1b; 0x72; 0x40;  (* SBB (% rsi) (Memop Quadword (%% (rdx,64))) *)
  0x48; 0x83; 0xd8; 0x00;  (* SBB (% rax) (Imm8 (word 0)) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rcx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x67; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r12) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x5f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% rbx) *)
  0x48; 0x83; 0xde; 0x00;  (* SBB (% rsi) (Imm8 (word 0)) *)
  0x48; 0x81; 0xe6; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rsi) (Imm32 (word 511)) *)
  0x48; 0x89; 0x77; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rsi) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x4e; 0x40;  (* MOV (% rcx) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x0f; 0xba; 0xe1; 0x08;
                           (* BT (% rcx) (Imm8 (word 8)) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rax) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rax) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rax) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x47; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rax) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x47; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rax) *)
  0x48; 0x8b; 0x46; 0x38;  (* MOV (% rax) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x47; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% rax) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x48; 0x81; 0xe1; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% rcx) (Imm32 (word 511)) *)
  0x48; 0x89; 0x4f; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rcx) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x56; 0x40;  (* MOV (% rdx) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0xc7; 0xc0; 0x00; 0xfe; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294966784)) *)
  0x48; 0x09; 0xd0;        (* OR (% rax) (% rdx) *)
  0x48; 0x89; 0x47; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rax) *)
  0x48; 0xc1; 0xea; 0x09;  (* SHR (% rdx) (Imm8 (word 9)) *)
  0x48; 0x83; 0xc2; 0x01;  (* ADD (% rdx) (Imm8 (word 1)) *)
  0x49; 0xb9; 0xf7; 0x9b; 0xc7; 0x6e; 0xe1; 0x48; 0x90; 0x44;
                           (* MOV (% r9) (Imm64 (word 4940528924288850935)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xc9;
                           (* MULX4 (% rcx,% rax) (% rdx,% r9) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0x06;
                           (* ADCX (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x49; 0xba; 0x51; 0xb8; 0x63; 0x76; 0x47; 0x36; 0x4a; 0xc4;
                           (* MOV (% r10) (Imm64 (word 14144177260267288657)) *)
  0xc4; 0x42; 0xfb; 0xf6; 0xc2;
                           (* MULX4 (% r8,% rax) (% rdx,% r10) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0x46; 0x08;
                           (* ADCX (% rax) (Memop Quadword (%% (rsi,8))) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% rax) (% rcx) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x49; 0xbb; 0x2f; 0x5a; 0xf6; 0x08; 0xb7; 0xfe; 0x33; 0x80;
                           (* MOV (% r11) (Imm64 (word 9238007322749852207)) *)
  0xc4; 0xc2; 0xfb; 0xf6; 0xcb;
                           (* MULX4 (% rcx,% rax) (% rdx,% r11) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0x46; 0x10;
                           (* ADCX (% rax) (Memop Quadword (%% (rsi,16))) *)
  0xf3; 0x49; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% rax) (% r8) *)
  0x48; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rax) *)
  0x48; 0xb8; 0x94; 0x69; 0xd0; 0x40; 0x7c; 0x78; 0x79; 0xae;
                           (* MOV (% rax) (Imm64 (word 12572212309840128404)) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xc0;
                           (* MULX4 (% r8,% rax) (% rdx,% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0x46; 0x18;
                           (* ADCX (% rax) (Memop Quadword (%% (rsi,24))) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% rax) (% rcx) *)
  0x48; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rax) *)
  0xb8; 0x05; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 5)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0x46; 0x20;
                           (* ADCX (% rax) (Memop Quadword (%% (rsi,32))) *)
  0xf3; 0x49; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% rax) (% r8) *)
  0x48; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rax) *)
  0x48; 0x89; 0xc8;        (* MOV (% rax) (% rcx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% rcx) (% rcx) *)
  0x48; 0x13; 0x4e; 0x28;  (* ADC (% rcx) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x89; 0x4f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rcx) *)
  0x48; 0x8b; 0x4e; 0x30;  (* MOV (% rcx) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x89; 0x4f; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rcx) *)
  0x48; 0x8b; 0x4e; 0x38;  (* MOV (% rcx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x89; 0x4f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% rcx) *)
  0x48; 0x8b; 0x4f; 0x40;  (* MOV (% rcx) (Memop Quadword (%% (rdi,64))) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0xf5;                    (* CMC *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0x49; 0x21; 0xd1;        (* AND (% r9) (% rdx) *)
  0x49; 0x21; 0xd2;        (* AND (% r10) (% rdx) *)
  0x49; 0x21; 0xd3;        (* AND (% r11) (% rdx) *)
  0x49; 0xb8; 0x94; 0x69; 0xd0; 0x40; 0x7c; 0x78; 0x79; 0xae;
                           (* MOV (% r8) (Imm64 (word 12572212309840128404)) *)
  0x49; 0x21; 0xd0;        (* AND (% r8) (% rdx) *)
  0x83; 0xe2; 0x05;        (* AND (% edx) (Imm8 (word 5)) *)
  0x4c; 0x29; 0x0f;        (* SUB (Memop Quadword (%% (rdi,0))) (% r9) *)
  0x4c; 0x19; 0x57; 0x08;  (* SBB (Memop Quadword (%% (rdi,8))) (% r10) *)
  0x4c; 0x19; 0x5f; 0x10;  (* SBB (Memop Quadword (%% (rdi,16))) (% r11) *)
  0x4c; 0x19; 0x47; 0x18;  (* SBB (Memop Quadword (%% (rdi,24))) (% r8) *)
  0x48; 0x19; 0x57; 0x20;  (* SBB (Memop Quadword (%% (rdi,32))) (% rdx) *)
  0x48; 0x19; 0x47; 0x28;  (* SBB (Memop Quadword (%% (rdi,40))) (% rax) *)
  0x48; 0x19; 0x47; 0x30;  (* SBB (Memop Quadword (%% (rdi,48))) (% rax) *)
  0x48; 0x19; 0x47; 0x38;  (* SBB (Memop Quadword (%% (rdi,56))) (% rax) *)
  0x19; 0xc1;              (* SBB (% ecx) (% eax) *)
  0x81; 0xe1; 0xff; 0x01; 0x00; 0x00;
                           (* AND (% ecx) (Imm32 (word 511)) *)
  0x48; 0x89; 0x4f; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rcx) *)
  0xc3                     (* RET *)
]];;

let p521_jscalarmulbase_mc,
    (p521_jscalarmulbase_table_data::_) =
  define_assert_relocs_from_elf "p521_jscalarmulbase_mc"
    "x86/p521/p521_jscalarmulbase.o"
    (fun b ADDR -> p521_jscalarmulbase_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p521_jscalarmulbase_tmc =
  define_trimmed "p521_jscalarmulbase_tmc" p521_jscalarmulbase_mc;;

let P521_JSCALARMULBASE_EXEC = X86_MK_EXEC_RULE p521_jscalarmulbase_tmc;;

(* ------------------------------------------------------------------------- *)
(* The precomputed table: the byte planes of the four tables of              *)
(* p521_comb_tab (132 bytes per entry) and 416 bytes of constants.           *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULBASE_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p521_jscalarmulbase_table_data <=>
   read (memory :> bytes(tab,84896)) s =
   num_of_bytelist p521_jscalarmulbase_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` p521_jscalarmulbase_table_data)]);;

(* ------------------------------------------------------------------------- *)
(* The routines blob: the code from 0xa3c of the object (0xa38 of the        *)
(* trimmed code) to the end, which has no relocations: the column            *)
(* routines at offsets 0 (top), 1375 and 3482 (last), the passes at          *)
(* 5366 (128 entries) and 8196 (256 entries), the local field                *)
(* operations dsub (13157) and quad (13351) and the copies of                *)
(* bignum_mul_p521 (13482), bignum_sqr_p521 (15185),                         *)
(* bignum_add_p521 (16432), bignum_sub_p521 (16597),                         *)
(* bignum_double_p521 (16752) and bignum_mod_n521_9 (16862).                 *)
(* ------------------------------------------------------------------------- *)

let c4_text,c4_consts,c4_rel =
  load_elf_x86 (load_file "x86/p521/p521_jscalarmulbase.o");;

let c4_blob_start = 2620;;

let p521_jscalarmulbase_routines_mc =
  define_word_list "p521_jscalarmulbase_routines_mc"
   (term_of_bytes (Bytes.sub c4_text 2620 (Bytes.length c4_text - 2620)));;

let P521_JSCALARMULBASE_ROUTINES_EXEC = X86_MK_EXEC_RULE p521_jscalarmulbase_routines_mc;;

let c4_dsub_tmc =
  define_word_list "c4_dsub_tmc" (term_of_bytes (Bytes.sub c4_text 15777 194));;

let C4_DSUB_EXEC = X86_MK_CORE_EXEC_RULE c4_dsub_tmc;;

let c4_quad_tmc =
  define_word_list "c4_quad_tmc" (term_of_bytes (Bytes.sub c4_text 15971 131));;

let C4_QUAD_EXEC = X86_MK_CORE_EXEC_RULE c4_quad_tmc;;

let c4_callee_offs = ["mul",13482; "sqr",15185; "add",16432; "sub",16597; "dbl",16752; "dsub",13157; "quad",13351; "modn",16862];;

(* dsub length 194 (core 3 .. 190), quad length 131 (core 0 .. 130) *)

(* ------------------------------------------------------------------------- *)
(* The local field operations: 2 * x - y (dsub) and 4 * x (quad),            *)
(* and the call forms of the field operations for the column                 *)
(* routines.                                                                 *)
(* ------------------------------------------------------------------------- *)

let c4_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

let C4_DSUB_CORRECT = time prove
 (`!z x y m n pc.
        nonoverlapping (word pc,0xc2) (z,8 * 9)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST c4_dsub_tmc) /\
                  read RIP s = word(pc + 0x3) /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,9) s = m /\
                  bignum_from_memory (y,9) s = n)
             (\s. read RIP s = word (pc + 0xbe) /\
                  (m < p_521 /\ n < p_521
                   ==> &(bignum_from_memory (z,9) s) = (&2 * &m - &n) rem &p_521))
          (MAYCHANGE [RIP; RSI; RAX; RCX; R8; R9; R10; R11; RBX; R12] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,9)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes (x,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (y,8 * 9)) s0` THEN
  X86_ACCSTEPS_TAC C4_DSUB_EXEC (11--19) (1--20) THEN
  SUBGOAL_THEN
   `m < p_521
    ==> bignum_of_wordlist
         [sum_s11; sum_s12; sum_s13; sum_s14; sum_s15; sum_s16; sum_s17;
          sum_s18; word_and sum_s19 (word 511)] = (2 * m) MOD p_521`
  MP_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `bit 8 (m_8:int64) <=> p_521 <= 2 * m`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[BIT_VAL_MOD] THEN
      SUBGOAL_THEN `val(m_8:int64) = m DIV 2 EXP 512`
      SUBST1_TAC THENL
       [EXPAND_TAC "m" THEN
        CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
        REWRITE_TAC[];
        MATCH_MP_TAC(MESON[MOD_LT]
         `y < n /\ (x <= y <=> q) ==> (x <= y MOD n <=> q)`) THEN
        UNDISCH_TAC `m < p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC
     [`521`;
      `if p_521 <= 2 * m then &(2 * m) - &p_521 else &(2 * m):real`] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[];
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      ALL_TAC;
      ASM_SIMP_TAC[MULT_2; MOD_ADD_CASES; GSYM NOT_LE; COND_SWAP] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN REAL_ARITH_TAC] THEN
    ABBREV_TAC `bb <=> p_521 <= 2 * m` THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_OF_NUM_MOD; p_521] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  ABBREV_TAC `d = bignum_of_wordlist
         [sum_s11; sum_s12; sum_s13; sum_s14; sum_s15; sum_s16; sum_s17;
          sum_s18; word_and sum_s19 (word 511)]` THEN
  X86_ACCSTEPS_TAC C4_DSUB_EXEC (21--29) (21--29) THEN
  SUBGOAL_THEN `carry_s29 <=> d < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
    MAP_EVERY EXPAND_TAC ["d"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  X86_ACCSTEPS_TAC C4_DSUB_EXEC [30;32;34;36;38;40;42;44;46] (30--48) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun dth ->
    SUBGOAL_THEN `(&2 * &m - &n) rem &p_521 = (&d - &n) rem &p_521` SUBST1_TAC THENL
     [REWRITE_TAC[dth] THEN REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL] THEN
      CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `d < p_521` ASSUME_TAC THENL
     [REWRITE_TAC[dth; MOD_LT_EQ; p_521] THEN ARITH_TAC; ALL_TAC]) THEN
  TRANS_TAC EQ_TRANS `if d < n then &d - &n + &p_521:int else &d - &n` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
    EXISTS_TAC `if d:num < n then --(&1):int else &0` THEN
    MAP_EVERY UNDISCH_TAC [`d < p_521`; `n < p_521`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_521] THEN INT_ARITH_TAC] THEN
  ONCE_REWRITE_TAC[int_eq] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
  REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th] THEN
  CONV_TAC SYM_CONV THEN
  CONV_TAC(RAND_CONV(RAND_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`521`; `&0:real`] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`d < p_521`; `n < p_521`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING; VAL_WORD_AND_MASK_WORD] THEN
    MATCH_MP_TAC(ARITH_RULE
     `x < 2 EXP (64 * 8) ==> x + 2 EXP 512 * n MOD 2 EXP 9 < 2 EXP 521`) THEN
    MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  ABBREV_TAC `bb <=> d:num < n` THEN MAP_EVERY EXPAND_TAC ["d"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let C4_DSUB_CALL_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 16),24) (z,8 * 9) /\
        ALL (nonoverlapping (word_sub stackpointer (word 16),16))
            [(word pc,LENGTH c4_dsub_tmc); (x,8 * 9); (y,8 * 9)] /\
        nonoverlapping (word pc,LENGTH c4_dsub_tmc) (z,8 * 9)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) c4_dsub_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,9) s = m /\
                  bignum_from_memory (y,9) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (m < p_521 /\ n < p_521
                   ==> &(bignum_from_memory (z,9) s) =
                       (&2 * &m - &n) rem &p_521))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,9);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  X86_PROMOTE_RETURN_STACK_TAC c4_dsub_tmc C4_DSUB_CORRECT
    `[RBX; R12]` 16);;

let C4_VAL_SHLD2 = prove
 (`!(a:int64) (b:int64).
     val(word_subword (word_join a b:int128) (62,64):int64) =
     4 * val a MOD 2 EXP 62 + val b DIV 2 EXP 62`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 64 = 64`] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN MP_TAC(ISPEC `b:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  SPEC_TAC(`val(a:int64)`,`x:num`) THEN SPEC_TAC(`val(b:int64)`,`y:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(2 EXP 64 * x + y) MOD 2 EXP 128 = 2 EXP 64 * x + y` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    SUBGOAL_THEN `2 EXP 64 * x <= 2 EXP 64 * (2 EXP 64 - 1)` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `y < 2 EXP 64` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 62`] DIVISION) THEN
  MP_TAC(SPECL [`y:num`; `2 EXP 62`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `q1 = x DIV 2 EXP 62` THEN ABBREV_TAC `r1 = x MOD 2 EXP 62` THEN
  ABBREV_TAC `q2 = y DIV 2 EXP 62` THEN ABBREV_TAC `r2 = y MOD 2 EXP 62` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q2 < 4` ASSUME_TAC THENL
   [UNDISCH_TAC `y < 2 EXP 64` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(2 EXP 64 * x + y) DIV 2 EXP 62 = 4 * x + q2` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r2:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q1:num` THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `r1 < 2 EXP 62` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let C4_VAL_QUAD_W0 = prove
 (`!(a:int64) (b:int64).
     val b < 512
     ==> val(word_or (word_shl a 2) (word_ushr b 7)) =
         4 * val a MOD 2 EXP 62 + val b DIV 2 EXP 7`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_and b (word 511):int64 = b` (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_AND_MASK_WORD] THEN
    MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o lhand o snd) THEN
  ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_64] THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`); VAL_WORD_AND_MASK_WORD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[prove(`2 EXP 64 = 4 * 2 EXP 62`, CONV_TAC NUM_REDUCE_CONV);
              prove(`2 EXP 2 = 4`, CONV_TAC NUM_REDUCE_CONV); MOD_MULT2]);;

let C4_QUAD_ARITH = time prove
 (`!h0 h1 h2 h3 h4 h5 h6 h7 l0 l1 l2 l3 l4 l5 l6 l7 hh ll.
     l0 < 2 EXP 62 /\ l1 < 2 EXP 62 /\ l2 < 2 EXP 62 /\ l3 < 2 EXP 62 /\
     l4 < 2 EXP 62 /\ l5 < 2 EXP 62 /\ l6 < 2 EXP 62 /\ l7 < 2 EXP 62 /\
     h0 < 4 /\ h1 < 4 /\ h2 < 4 /\ h3 < 4 /\ h4 < 4 /\ h5 < 4 /\ h6 < 4 /\
     h7 < 4 /\ hh < 4 /\ ll < 2 EXP 7 /\
     (h0 * 2 EXP 62 + l0) + 2 EXP 64 * ((h1 * 2 EXP 62 + l1) +
     2 EXP 64 * ((h2 * 2 EXP 62 + l2) + 2 EXP 64 * ((h3 * 2 EXP 62 + l3) +
     2 EXP 64 * ((h4 * 2 EXP 62 + l4) + 2 EXP 64 * ((h5 * 2 EXP 62 + l5) +
     2 EXP 64 * ((h6 * 2 EXP 62 + l6) + 2 EXP 64 * ((h7 * 2 EXP 62 + l7) +
     2 EXP 64 * (hh * 2 EXP 7 + ll)))))))) < p_521
     ==> 4 * ((h0 * 2 EXP 62 + l0) + 2 EXP 64 * ((h1 * 2 EXP 62 + l1) +
          2 EXP 64 * ((h2 * 2 EXP 62 + l2) + 2 EXP 64 * ((h3 * 2 EXP 62 + l3) +
          2 EXP 64 * ((h4 * 2 EXP 62 + l4) + 2 EXP 64 * ((h5 * 2 EXP 62 + l5) +
          2 EXP 64 * ((h6 * 2 EXP 62 + l6) + 2 EXP 64 * ((h7 * 2 EXP 62 + l7) +
          2 EXP 64 * (hh * 2 EXP 7 + ll))))))))) =
         hh * p_521 +
         ((4 * l0 + hh) + 2 EXP 64 * ((4 * l1 + h0) + 2 EXP 64 * ((4 * l2 + h1) +
          2 EXP 64 * ((4 * l3 + h2) + 2 EXP 64 * ((4 * l4 + h3) +
          2 EXP 64 * ((4 * l5 + h4) + 2 EXP 64 * ((4 * l6 + h5) +
          2 EXP 64 * ((4 * l7 + h6) + 2 EXP 64 * (4 * ll + h7))))))))) /\
         ((4 * l0 + hh) + 2 EXP 64 * ((4 * l1 + h0) + 2 EXP 64 * ((4 * l2 + h1) +
          2 EXP 64 * ((4 * l3 + h2) + 2 EXP 64 * ((4 * l4 + h3) +
          2 EXP 64 * ((4 * l5 + h4) + 2 EXP 64 * ((4 * l6 + h5) +
          2 EXP 64 * ((4 * l7 + h6) + 2 EXP 64 * (4 * ll + h7))))))))) < p_521`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p_521] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `hh = 3 \/ hh <= 2` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

let C4_QUAD_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x83) (z,8 * 9) /\
        (x = z \/ nonoverlapping (x,8 * 9) (z,8 * 9))
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST c4_quad_tmc) /\
                  read RIP s = word pc /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,9) s = n)
             (\s. read RIP s = word (pc + 0x82) /\
                  (n < p_521
                   ==> bignum_from_memory (z,9) s = (4 * n) MOD p_521))
            (MAYCHANGE [RIP; RAX; RCX; RDX; R8] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bignum(z,9)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 9)) s0` THEN
  X86_STEPS_TAC C4_QUAD_EXEC (1--31) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(n_8:int64) < 512` ASSUME_TAC THENL
   [SUBGOAL_THEN `val(n_8:int64) = n DIV 2 EXP 512` SUBST1_TAC THENL
     [EXPAND_TAC "n" THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN REFL_TAC;
      UNDISCH_TAC `n < p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC];
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `val(n_8:int64) DIV 2 EXP 7` THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  ASM_SIMP_TAC[C4_VAL_QUAD_W0; C4_VAL_SHLD2] THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`); VAL_WORD_AND_MASK_WORD;
              C4_VAL_SHLD2] THEN
  UNDISCH_TAC `n < p_521` THEN EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; ADD_CLAUSES; MULT_CLAUSES] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 512 ==> x < 2 EXP 62`] THEN
  SUBGOAL_THEN
   `(4 * val(n_8:int64) + val(n_7:int64) DIV 2 EXP 62) MOD 2 EXP 9 =
    4 * val n_8 MOD 2 EXP 7 + val n_7 DIV 2 EXP 62`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `val(n_8:int64) DIV 2 EXP 7` THEN
    MP_TAC(SPECL [`val(n_8:int64)`; `2 EXP 7`] DIVISION) THEN
    MP_TAC(SPECL [`val(n_7:int64)`; `2 EXP 62`] DIVISION) THEN
    MP_TAC(ISPEC `n_7:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64; EXP_EQ_0; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun i ->
    let v = mk_comb(`val:int64->num`, mk_var("n_"^string_of_int i,`:int64`)) in
    MP_TAC(ISPEC (mk_var("n_"^string_of_int i,`:int64`)) VAL_BOUND) THEN
    MP_TAC(SPECL [v; `2 EXP 62`] DIVISION) THEN
    ABBREV_TAC (mk_eq(mk_var("h"^string_of_int i,`:num`),
                      mk_binop `DIV` v `2 EXP 62`)) THEN
    ABBREV_TAC (mk_eq(mk_var("l"^string_of_int i,`:num`),
                      mk_binop `MOD` v `2 EXP 62`)) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ; DIMINDEX_64] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN DISCH_TAC)
   [0] THEN
  MAP_EVERY (fun i ->
    let v = mk_comb(`val:int64->num`, mk_var("n_"^string_of_int i,`:int64`)) in
    MP_TAC(ISPEC (mk_var("n_"^string_of_int i,`:int64`)) VAL_BOUND) THEN
    MP_TAC(SPECL [v; `2 EXP 62`] DIVISION) THEN
    ABBREV_TAC (mk_eq(mk_var("h"^string_of_int i,`:num`),
                      mk_binop `DIV` v `2 EXP 62`)) THEN
    ABBREV_TAC (mk_eq(mk_var("l"^string_of_int i,`:num`),
                      mk_binop `MOD` v `2 EXP 62`)) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ; DIMINDEX_64] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN DISCH_TAC)
   (1--7) THEN
  MP_TAC(SPECL [`val(n_8:int64)`; `2 EXP 7`] DIVISION) THEN
  ABBREV_TAC `hh = val(n_8:int64) DIV 2 EXP 7` THEN
  ABBREV_TAC `ll = val(n_8:int64) MOD 2 EXP 7` THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> SUBST1_TAC th THEN ASSUME_TAC th) ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `h0 < 4 /\ h1 < 4 /\ h2 < 4 /\ h3 < 4 /\ h4 < 4 /\ h5 < 4 /\
                h6 < 4 /\ h7 < 4 /\ hh < 4` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC (map (fun i -> subst [mk_var("h"^string_of_int i,`:num`),`h:num`;
         mk_var("l"^string_of_int i,`:num`),`l:num`] `h * 2 EXP 62 + l < 2 EXP 64`) (0--7)) THEN
    UNDISCH_TAC `val(n_8:int64) < 512` THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `val(n_8:int64)` then SUBST1_TAC th else NO_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h0:num`; `h1:num`; `h2:num`; `h3:num`; `h4:num`; `h5:num`; `h6:num`;
                `h7:num`; `l0:num`; `l1:num`; `l2:num`; `l3:num`; `l4:num`; `l5:num`;
                `l6:num`; `l7:num`; `hh:num`; `ll:num`] C4_QUAD_ARITH) THEN
  ASM_REWRITE_TAC[]);;

let C4_QUAD_CALL_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH c4_quad_tmc) (z,8 * 9) /\
        nonoverlapping (stackpointer,8) (z,8 * 9) /\
        (x = z \/ nonoverlapping (x,8 * 9) (z,8 * 9))
        ==> ensures x86
             (\s. bytes_loaded s (word pc) c4_quad_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,9) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (n < p_521
                   ==> bignum_from_memory (z,9) s = (4 * n) MOD p_521))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,9)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC c4_quad_tmc C4_QUAD_CORRECT);;

let C4_MUL_SHARP = time (X86_SIMD_SHARPEN_RULE BIGNUM_MUL_P521_NOIBT_SUBROUTINE_CORRECT)
  (X86_PROMOTE_RETURN_STACK_TAC bignum_mul_p521_tmc BIGNUM_MUL_P521_CORRECT
    `[RBX; RBP; R12; R13; R14; R15]` 112);;
let C4_SQR_SHARP = time (X86_SIMD_SHARPEN_RULE BIGNUM_SQR_P521_NOIBT_SUBROUTINE_CORRECT)
  (X86_PROMOTE_RETURN_STACK_TAC bignum_sqr_p521_tmc BIGNUM_SQR_P521_CORRECT
    `[RBP; R12; R13; R14; R15]` 104);;
let C4_ADD_SHARP = time (X86_SIMD_SHARPEN_RULE BIGNUM_ADD_P521_NOIBT_SUBROUTINE_CORRECT)
  (X86_PROMOTE_RETURN_STACK_TAC bignum_add_p521_tmc BIGNUM_ADD_P521_CORRECT `[RBX; R12]` 16);;
let C4_SUB_SHARP = time (X86_SIMD_SHARPEN_RULE BIGNUM_SUB_P521_NOIBT_SUBROUTINE_CORRECT)
  (X86_PROMOTE_RETURN_STACK_TAC bignum_sub_p521_tmc BIGNUM_SUB_P521_CORRECT `[RBX; R12]` 16);;
let C4_DBL_SHARP = time (X86_SIMD_SHARPEN_RULE BIGNUM_DOUBLE_P521_NOIBT_SUBROUTINE_CORRECT)
  (X86_PROMOTE_RETURN_NOSTACK_TAC bignum_double_p521_tmc BIGNUM_DOUBLE_P521_CORRECT);;
let C4_DSUB_SHARP = time (X86_SIMD_SHARPEN_RULE C4_DSUB_CALL_CORRECT)
  (X86_PROMOTE_RETURN_STACK_TAC c4_dsub_tmc C4_DSUB_CORRECT `[RBX; R12]` 16);;
let C4_QUAD_SHARP = time (X86_SIMD_SHARPEN_RULE C4_QUAD_CALL_CORRECT)
  (X86_PROMOTE_RETURN_NOSTACK_TAC c4_quad_tmc C4_QUAD_CORRECT);;

let c4_callee op =
  let off = assoc op c4_callee_offs in
  let two = [`read RDI s`; `read RSI s`; `read RDX s`;
             `read(memory :> bytes(read RSI s,8 * 9)) s`;
             `read(memory :> bytes(read RDX s,8 * 9)) s`]
  and one = [`read RDI s`; `read RSI s`;
             `read(memory :> bytes(read RSI s,8 * 9)) s`] in
  let tmc,th,args =
    match op with
      "mul" -> bignum_mul_p521_tmc,C4_MUL_SHARP,two
    | "sqr" -> bignum_sqr_p521_tmc,C4_SQR_SHARP,one
    | "add" -> bignum_add_p521_tmc,C4_ADD_SHARP,two
    | "sub" -> bignum_sub_p521_tmc,C4_SUB_SHARP,two
    | "dbl" -> bignum_double_p521_tmc,C4_DBL_SHARP,one
    | "dsub" -> c4_dsub_tmc,C4_DSUB_SHARP,two
    | "quad" -> c4_quad_tmc,C4_QUAD_SHARP,one
    | _ -> failwith "c4_callee" in
  off,tmc,th,args;;

let C4_NODE_MUL = prove
 (`!v a b. v = (a * b) MOD p_521
           ==> p521_comb_mul (&a) (&b) = &v /\ v < p_521`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p521_comb_mul; INT_OF_NUM_MUL; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_521] THEN ARITH_TAC);;

let C4_NODE_SQR = prove
 (`!v a. v = (a EXP 2) MOD p_521
         ==> p521_comb_sqr (&a) = &v /\ v < p_521`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p521_comb_sqr; INT_OF_NUM_POW; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_521] THEN ARITH_TAC);;

let C4_NODE_ADD = prove
 (`!v a b. v = (a + b) MOD p_521
           ==> p521_comb_add (&a) (&b) = &v /\ v < p_521`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p521_comb_add; INT_OF_NUM_ADD; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_521] THEN ARITH_TAC);;

let C4_NODE_DBL = prove
 (`!v a. v = (2 * a) MOD p_521
         ==> p521_comb_dbl (&a) = &v /\ v < p_521`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p521_comb_dbl; INT_OF_NUM_MUL; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_521] THEN ARITH_TAC);;

let C4_NODE_QUAD = prove
 (`!v a. v = (4 * a) MOD p_521
         ==> p521_comb_quad (&a) = &v /\ v < p_521`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p521_comb_quad; INT_OF_NUM_MUL; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_521] THEN ARITH_TAC);;

let C4_INT_REM_P521_LT = prove
 (`!v x. &v = x rem &p_521 ==> v < p_521`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_REM THEN
  REWRITE_TAC[INT_OF_NUM_LT; p_521] THEN ARITH_TAC);;

let C4_NODE_SUB = prove
 (`!v a b. &v = (&a - &b) rem &p_521
           ==> p521_comb_sub (&a) (&b) = &v /\ v < p_521`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[p521_comb_sub];
                  FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP C4_INT_REM_P521_LT)]);;

let C4_NODE_DSUB = prove
 (`!v a b. &v = (&2 * &a - &b) rem &p_521
           ==> p521_comb_dsub (&a) (&b) = &v /\ v < p_521`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[p521_comb_dsub];
                  FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP C4_INT_REM_P521_LT)]);;

let c4_node_thm op =
  match op with
    "mul" -> C4_NODE_MUL | "sqr" -> C4_NODE_SQR | "add" -> C4_NODE_ADD
  | "dbl" -> C4_NODE_DBL | "quad" -> C4_NODE_QUAD | "sub" -> C4_NODE_SUB
  | "dsub" -> C4_NODE_DSUB | _ -> failwith "c4_node_thm";;

let C4_CALL_TACS (mc,execth) =
  let mk op =
    let off,tmc,th,args = c4_callee op in
    op, X86_SUBROUTINE_SIM_TAC (mc,execth,off,tmc,th)
          (args @ [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
                   `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) in
  map mk ["mul"; "sqr"; "add"; "sub"; "dbl"; "dsub"; "quad"];;

let c4_blob_call_tacs = C4_CALL_TACS (p521_jscalarmulbase_routines_mc,P521_JSCALARMULBASE_ROUTINES_EXEC);;

let C4_COL_ACTION_TAC execth calltacs (op,dest,nsteps,toff) (asl,w) =
  let n = c4_state_num (asl,w) in
  let k = n + nsteps + 1 in
  let sv = mk_var("s"^string_of_int k,`:x86state`) in
  let addr = if toff = 0 then `stackpointer:int64`
             else mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
                          mk_comb(`word:num->int64`,mk_small_numeral toff)) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
                 `read (memory :> bytes(a,8 * 9)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let v = mk_primed_var avoids (mk_var(dest,`:num`)) in
  let is_res th =
    let c = concl th in
    is_eq c && (lhs c = v || lhs c = mk_comb(`int_of_num`,v)) in
  (X86_STEPS_TAC execth ((n+1)--(n+nsteps)) THEN
   assoc op calltacs k THEN
   ABBREV_TAC (mk_eq(v,rd)) THEN
   FIRST_X_ASSUM(fun th ->
     if is_res th then STRIP_ASSUME_TAC(MATCH_MP (c4_node_thm op) th)
     else NO_TAC)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The digits of the comb: the indices and the negation masks of             *)
(* the 64 lookups, computed by a loop over the 16 columns.                   *)
(* ------------------------------------------------------------------------- *)

let p521_c4_idxw = new_definition
 `p521_c4_idxw (bs:bool list) =
    let t = LENGTH bs in
    let win = nsum (0..t-1) (\v. 2 EXP v * bitval(EL v bs)) in
    if EL (t - 1) bs then win MOD 2 EXP (t - 1)
    else (2 EXP (t - 1) - 1) - win MOD 2 EXP (t - 1)`;;

let c4_dig0_goal = `!pc tables w0 w1 w2 w3 w4 w5 w6 w7 w8 p.
    nonoverlapping (word pc,LENGTH(p521_jscalarmulbase_tmc pc tables)) (p,144)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) (p521_jscalarmulbase_tmc pc tables) /\
          read RIP s = word(pc + 648) /\
          read R8 s = w0 /\
          read R9 s = w1 /\
          read R10 s = w2 /\
          read R11 s = w3 /\
          read RBX s = w4 /\
          read RBP s = w5 /\
          read R12 s = w6 /\
          read R13 s = w7 /\
          read R14 s = w8 /\
          read RDI s = p)
     (\s. read RIP s = word(pc + 767) /\
          read (memory :> bytes8 (word_add p (word 16))) s = word(p521_c4_idxw [bit 16 w6; bit 32 w6; bit 48 w6; bit 0 w7; bit 16 w7; bit 32 w7; bit 48 w7; bit 0 w8]) /\
          read (memory :> bytes8 (word_add p (word 96))) s = word(if bit 0 w8 then 0 else 255))
     (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes8 (word_add p (word 16)); memory :> bytes8 (word_add p (word 96))])`;;
let c4_dig1_goal = `!pc tables w0 w1 w2 w3 w4 w5 w6 w7 w8 p.
    nonoverlapping (word pc,LENGTH(p521_jscalarmulbase_tmc pc tables)) (p,144)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) (p521_jscalarmulbase_tmc pc tables) /\
          read RIP s = word(pc + 767) /\
          read R8 s = w0 /\
          read R9 s = w1 /\
          read R10 s = w2 /\
          read R11 s = w3 /\
          read RBX s = w4 /\
          read RBP s = w5 /\
          read R12 s = w6 /\
          read R13 s = w7 /\
          read R14 s = w8 /\
          read RDI s = p)
     (\s. read RIP s = word(pc + 886) /\
          read (memory :> bytes8 (word_add p (word 32))) s = word(p521_c4_idxw [bit 16 w4; bit 32 w4; bit 48 w4; bit 0 w5; bit 16 w5; bit 32 w5; bit 48 w5; bit 0 w6]) /\
          read (memory :> bytes8 (word_add p (word 112))) s = word(if bit 0 w6 then 0 else 255))
     (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes8 (word_add p (word 32)); memory :> bytes8 (word_add p (word 112))])`;;
let c4_dig2_goal = `!pc tables w0 w1 w2 w3 w4 w5 w6 w7 w8 p.
    nonoverlapping (word pc,LENGTH(p521_jscalarmulbase_tmc pc tables)) (p,144)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) (p521_jscalarmulbase_tmc pc tables) /\
          read RIP s = word(pc + 886) /\
          read R8 s = w0 /\
          read R9 s = w1 /\
          read R10 s = w2 /\
          read R11 s = w3 /\
          read RBX s = w4 /\
          read RBP s = w5 /\
          read R12 s = w6 /\
          read R13 s = w7 /\
          read R14 s = w8 /\
          read RDI s = p)
     (\s. read RIP s = word(pc + 1008) /\
          read (memory :> bytes8 (word_add p (word 48))) s = word(p521_c4_idxw [bit 16 w2; bit 32 w2; bit 48 w2; bit 0 w3; bit 16 w3; bit 32 w3; bit 48 w3; bit 0 w4]) /\
          read (memory :> bytes8 (word_add p (word 128))) s = word(if bit 0 w4 then 0 else 255))
     (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes8 (word_add p (word 48)); memory :> bytes8 (word_add p (word 128))])`;;
let c4_dig3_goal = `!pc tables w0 w1 w2 w3 w4 w5 w6 w7 w8 p.
    nonoverlapping (word pc,LENGTH(p521_jscalarmulbase_tmc pc tables)) (p,144)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) (p521_jscalarmulbase_tmc pc tables) /\
          read RIP s = word(pc + 1008) /\
          read R8 s = w0 /\
          read R9 s = w1 /\
          read R10 s = w2 /\
          read R11 s = w3 /\
          read RBX s = w4 /\
          read RBP s = w5 /\
          read R12 s = w6 /\
          read R13 s = w7 /\
          read R14 s = w8 /\
          read RDI s = p)
     (\s. read RIP s = word(pc + 1138) /\
          read (memory :> bytes8 p) s = word(p521_c4_idxw [bit 0 w0; bit 16 w0; bit 32 w0; bit 48 w0; bit 0 w1; bit 16 w1; bit 32 w1; bit 48 w1; bit 0 w2]) /\
          read (memory :> bytes8 (word_add p (word 80))) s = word(if bit 0 w2 then 0 else 255))
     (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes8 p; memory :> bytes8 (word_add p (word 80))])`;;
let c4_dig_ninstr = [39; 39; 39; 42];;

let C4_DIG_TAC m =
  let ni = el m c4_dig_ninstr in
  REWRITE_TAC[fst P521_JSCALARMULBASE_EXEC; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC P521_JSCALARMULBASE_EXEC (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p521_c4_idxw; LENGTH] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_USHR; DIMINDEX_32;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  W(fun (asl,w) ->
     let bits = find_terms (fun t -> match t with
                  Comb(Comb(Const("bit",_),n),Var(_,_)) -> is_numeral n
                | _ -> false) w in
     MAP_EVERY BOOL_CASES_TAC (setify bits)) THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(REDEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV));;

let C4_DIG0 = time prove(c4_dig0_goal, C4_DIG_TAC 0);;
let C4_DIG1 = time prove(c4_dig1_goal, C4_DIG_TAC 1);;
let C4_DIG2 = time prove(c4_dig2_goal, C4_DIG_TAC 2);;
let C4_DIG3 = time prove(c4_dig3_goal, C4_DIG_TAC 3);;

(* Byte sequences and the control vectors written by the digit loop. *)

let p521_c4_bseq = define
 `p521_c4_bseq (f:num->num) 0 = 0 /\
  p521_c4_bseq f (SUC i) = p521_c4_bseq f i + 2 EXP (8 * i) * (f i MOD 256)`;;

let p521_c4_vec = new_definition
 `p521_c4_vec (f:num->num) = (word(p521_c4_bseq f 16):int128)`;;

let P521_C4_MOD256_LE = prove
 (`!x. x MOD 256 <= 255`,
  GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `x < 256 ==> x <= 255`) THEN
  REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let P521_C4_BSEQ_BOUND = prove
 (`!f i. p521_c4_bseq f i < 2 EXP (8 * i)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[p521_c4_bseq] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC i = 8 * i + 8`; EXP_ADD] THEN
  SUBGOAL_THEN `2 EXP (8 * i) * (f:num->num) i MOD 256 <= 2 EXP (8 * i) * 255`
  MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL; P521_C4_MOD256_LE]; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let P521_C4_BSEQ_ADD = prove
 (`!f m n. p521_c4_bseq f (m + n) =
           p521_c4_bseq f m + 2 EXP (8 * m) * p521_c4_bseq (\j. f(m + j)) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; p521_c4_bseq; MULT_CLAUSES] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; MULT_ASSOC] THEN ARITH_TAC);;

let P521_C4_BSEQ_EQ = prove
 (`!f g i. (!j. j < i ==> f j = g j) ==> p521_c4_bseq f i = p521_c4_bseq g i`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[p521_c4_bseq] THEN
  DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `j < i ==> j < SUC i`];
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let P521_C4_DIGIT_UNIQ = prove
 (`!a b c d e. a < e /\ c < e /\ a + e * b = c + e * d ==> a = c /\ b = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a + e * b) MOD e = a /\ (a + e * b) DIV e = b /\
                (c + e * d) MOD e = c /\ (c + e * d) DIV e = d` MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `b:num`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `a:num`;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `d:num`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `c:num`] THEN
    (CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
    ASM_MESON_TAC[]]);;

let P521_C4_BSEQ_DIGIT = prove
 (`!f n k. k < n ==> (p521_c4_bseq f n DIV 2 EXP (8 * k)) MOD 256 = f k MOD 256`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n = k + 1 + (n - k - 1)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[P521_C4_BSEQ_ADD] THEN
  REWRITE_TAC[ONE; p521_c4_bseq; ADD_CLAUSES; MULT_CLAUSES; EXP] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  SIMP_TAC[GSYM ADD_ASSOC; ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT_ADD;
           EXP_EQ_0; ARITH_EQ; DIV_LT; P521_C4_BSEQ_BOUND] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC 0 = 8`] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let P521_C4_WORD_MOD_BYTE = prove
 (`!x. (word(x MOD 256):byte) = word x`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; GSYM DIMINDEX_8; WORD_MOD_SIZE]);;

let P521_C4_READ_BYTES128 = prove
 (`!a s. read (memory :> bytes128 a) s = word(read (memory :> bytes(a,16)) s)`,
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read]);;

let P521_C4_BSEQ_PREFIX = prove
 (`!(a:int64) f n k s.
        read (memory :> bytes(a,n)) s = p521_c4_bseq f n /\ k <= n
        ==> read (memory :> bytes(a,k)) s = p521_c4_bseq f k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `k:num`; `read memory s`] READ_BYTES_MOD) THEN
  ASM_SIMP_TAC[ARITH_RULE `k <= n ==> MIN n k = k`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `n = k + (n - k)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[P521_C4_BSEQ_ADD] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
  SIMP_TAC[MOD_LT; P521_C4_BSEQ_BOUND]);;

let P521_C4_BSEQ_BYTE = prove
 (`!(a:int64) f n k s.
        read (memory :> bytes(a,n)) s = p521_c4_bseq f n /\ k < n
        ==> read (memory :> bytes8 (word_add a (word k))) s = word(f k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM WORD_VAL] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`word_add a (word k):int64`; `n - k:num`; `1`;
                 `read memory s`] READ_BYTES_MOD) THEN
  ASM_SIMP_TAC[ARITH_RULE `k < n ==> MIN (n - k) 1 = 1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM READ_BYTES_DIV] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[P521_C4_BSEQ_DIGIT] THEN
  REWRITE_TAC[P521_C4_WORD_MOD_BYTE; WORD_VAL]);;

let P521_C4_BSEQ_STEP = prove
 (`!(a:int64) f i s.
        read (memory :> bytes(a,i)) s = p521_c4_bseq f i /\
        read (memory :> bytes8 (word_add a (word i))) s = word(f i)
        ==> read (memory :> bytes(a,i + 1)) s = p521_c4_bseq f (i + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  REWRITE_TAC[READ_BYTES_COMBINE; READ_BYTES_BYTES8] THEN
  ASM_REWRITE_TAC[GSYM ADD1; p521_c4_bseq] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_C4_VEC_SUBWORD = prove
 (`!f c. c < 16 ==> word_subword (p521_c4_vec f) (8 * c,8):byte = word(f c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_c4_vec] THEN
  ONCE_REWRITE_TAC[GSYM WORD_VAL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_8; DIMINDEX_128] THEN
  SIMP_TAC[MOD_LT; REWRITE_RULE[ARITH_RULE `8 * 16 = 128`]
             (SPECL [`f:num->num`; `16`] P521_C4_BSEQ_BOUND)] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[P521_C4_BSEQ_DIGIT]);;

let P521_C4_BYTES_SPLIT8 = prove
 (`!(a:int64) s. read (memory :> bytes(a,16)) s =
                 read (memory :> bytes(a,8)) s +
                 2 EXP 64 * read (memory :> bytes(word_add a (word 8),8)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `16 = 8 + 8`; READ_BYTES_COMBINE] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P521_C4_BSEQ_HALVES = prove
 (`!(a:int64) f s. read (memory :> bytes(a,16)) s = p521_c4_bseq f 16
     ==> read (memory :> bytes(a,8)) s = p521_c4_bseq f 8 /\
         read (memory :> bytes(word_add a (word 8),8)) s =
         p521_c4_bseq (\j. f(8 + j)) 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P521_C4_BYTES_SPLIT8] THEN
  REWRITE_TAC[ARITH_RULE `16 = 8 + 8`; P521_C4_BSEQ_ADD] THEN
  DISCH_TAC THEN MATCH_MP_TAC P521_C4_DIGIT_UNIQ THEN
  EXISTS_TAC `2 EXP 64` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `64 = 8 * 8`; READ_BYTES_BOUND; P521_C4_BSEQ_BOUND]);;

let P521_C4_BSEQ_SPLICE = prove
 (`!(a:int64) f g s.
    read (memory :> bytes(a,16)) s = p521_c4_bseq f 16 /\
    read (memory :> bytes(word_add a (word 16),16)) s = p521_c4_bseq g 16
    ==> read (memory :> bytes(word_add a (word 8),16)) s =
        p521_c4_bseq (\j. if j < 8 then f(8 + j) else g(j - 8)) 16`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP P521_C4_BSEQ_HALVES)) THEN
  REWRITE_TAC[P521_C4_BYTES_SPLIT8] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `16 = 8 + 8`; P521_C4_BSEQ_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN BINOP_TAC THENL
   [MATCH_MP_TAC P521_C4_BSEQ_EQ THEN SIMP_TAC[];
    AP_TERM_TAC THEN MATCH_MP_TAC P521_C4_BSEQ_EQ THEN
    SIMP_TAC[ARITH_RULE `~(8 + j < 8) /\ (8 + j) - 8 = j`]]);;

let P521_C4_BSEQ_OF_NUM = prove
 (`!x n. p521_c4_bseq (\j. x DIV 2 EXP (8 * j)) n = x MOD 2 EXP (8 * n)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[p521_c4_bseq] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_1] THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC n = 8 * n + 8`; EXP_ADD; MOD_MULT_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_C4_READ_BYTES64 = prove
 (`!a s. read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)`,
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read]);;

let P521_C4_VAL_READ_BYTES64 = prove
 (`!a s. val(read (memory :> bytes64 a) s) = read (memory :> bytes(a,8)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P521_C4_READ_BYTES64; VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `64 = 8 * 8`; READ_BYTES_BOUND]);;

let P521_C4_BSEQ_SPLICE64 = prove
 (`!(a:int64) f (w:int64) s.
    read (memory :> bytes(a,16)) s = p521_c4_bseq f 16 /\
    read (memory :> bytes64 (word_add a (word 16))) s = w
    ==> read (memory :> bytes(word_add a (word 8),16)) s =
        p521_c4_bseq (\j. if j < 8 then f(8 + j)
                          else val w DIV 2 EXP (8 * (j - 8))) 16`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P521_C4_BSEQ_HALVES)
    (MP_TAC o AP_TERM `val:int64->num`)) THEN
  REWRITE_TAC[P521_C4_VAL_READ_BYTES64] THEN
  REWRITE_TAC[P521_C4_BYTES_SPLIT8] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `16 = 8 + 8`; P521_C4_BSEQ_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN BINOP_TAC THENL
   [MATCH_MP_TAC P521_C4_BSEQ_EQ THEN SIMP_TAC[];
    AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `~(8 + j < 8) /\ (8 + j) - 8 = j`] THEN
    REWRITE_TAC[P521_C4_BSEQ_OF_NUM] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[ARITH_RULE `18446744073709551616 = 2 EXP 64`; VAL_BOUND_64]]);;

let c4_idx0_goal = `!n i. p521_c4_idxw [bit 16 (word(p521_comb_b n DIV 2 EXP (384 + i)):int64); bit 32 (word(p521_comb_b n DIV 2 EXP (384 + i)):int64); bit 48 (word(p521_comb_b n DIV 2 EXP (384 + i)):int64); bit 0 (word(p521_comb_b n DIV 2 EXP (448 + i)):int64); bit 16 (word(p521_comb_b n DIV 2 EXP (448 + i)):int64); bit 32 (word(p521_comb_b n DIV 2 EXP (448 + i)):int64); bit 48 (word(p521_comb_b n DIV 2 EXP (448 + i)):int64); bit 0 (word(p521_comb_b n DIV 2 EXP (512 + i)):int64)] = p521_comb_idx n i 0 /\
       (bit 0 (word(p521_comb_b n DIV 2 EXP (512 + i)):int64) <=> p521_comb_top n i 0)`;;
let c4_idx1_goal = `!n i. p521_c4_idxw [bit 16 (word(p521_comb_b n DIV 2 EXP (256 + i)):int64); bit 32 (word(p521_comb_b n DIV 2 EXP (256 + i)):int64); bit 48 (word(p521_comb_b n DIV 2 EXP (256 + i)):int64); bit 0 (word(p521_comb_b n DIV 2 EXP (320 + i)):int64); bit 16 (word(p521_comb_b n DIV 2 EXP (320 + i)):int64); bit 32 (word(p521_comb_b n DIV 2 EXP (320 + i)):int64); bit 48 (word(p521_comb_b n DIV 2 EXP (320 + i)):int64); bit 0 (word(p521_comb_b n DIV 2 EXP (384 + i)):int64)] = p521_comb_idx n i 1 /\
       (bit 0 (word(p521_comb_b n DIV 2 EXP (384 + i)):int64) <=> p521_comb_top n i 1)`;;
let c4_idx2_goal = `!n i. p521_c4_idxw [bit 16 (word(p521_comb_b n DIV 2 EXP (128 + i)):int64); bit 32 (word(p521_comb_b n DIV 2 EXP (128 + i)):int64); bit 48 (word(p521_comb_b n DIV 2 EXP (128 + i)):int64); bit 0 (word(p521_comb_b n DIV 2 EXP (192 + i)):int64); bit 16 (word(p521_comb_b n DIV 2 EXP (192 + i)):int64); bit 32 (word(p521_comb_b n DIV 2 EXP (192 + i)):int64); bit 48 (word(p521_comb_b n DIV 2 EXP (192 + i)):int64); bit 0 (word(p521_comb_b n DIV 2 EXP (256 + i)):int64)] = p521_comb_idx n i 2 /\
       (bit 0 (word(p521_comb_b n DIV 2 EXP (256 + i)):int64) <=> p521_comb_top n i 2)`;;
let c4_idx3_goal = `!n i. p521_c4_idxw [bit 0 (word(p521_comb_b n DIV 2 EXP (i)):int64); bit 16 (word(p521_comb_b n DIV 2 EXP (i)):int64); bit 32 (word(p521_comb_b n DIV 2 EXP (i)):int64); bit 48 (word(p521_comb_b n DIV 2 EXP (i)):int64); bit 0 (word(p521_comb_b n DIV 2 EXP (64 + i)):int64); bit 16 (word(p521_comb_b n DIV 2 EXP (64 + i)):int64); bit 32 (word(p521_comb_b n DIV 2 EXP (64 + i)):int64); bit 48 (word(p521_comb_b n DIV 2 EXP (64 + i)):int64); bit 0 (word(p521_comb_b n DIV 2 EXP (128 + i)):int64)] = p521_comb_idx n i 3 /\
       (bit 0 (word(p521_comb_b n DIV 2 EXP (128 + i)):int64) <=> p521_comb_top n i 3)`;;

(* The digit index lemmas (register form) and the shifts of B. *)

let P521_C4_BIT_WORD_DIV = prove
 (`!B e r. r < 64
           ==> (bit r (word(B DIV 2 EXP e):int64) <=> ODD(B DIV 2 EXP (e + r)))`,
  SIMP_TAC[BIT_WORD; DIMINDEX_64; DIV_DIV; GSYM EXP_ADD]);;

let C4_EXP_NORM_CONV =
  ONCE_DEPTH_CONV (fun t -> if is_binop `(EXP):num->num->num` t && lhand t = `2`
                       then RAND_CONV NUM_NORMALIZE_CONV t
                       else failwith "C4_EXP_NORM_CONV");;

let C4_IDXR_TAC =
  REPEAT GEN_TAC THEN
  SIMP_TAC[P521_C4_BIT_WORD_DIV; ARITH] THEN
  REWRITE_TAC[p521_c4_idxw; p521_comb_idx; p521_comb_win; p521_comb_top;
              p521_comb_teeth; p521_comb_base; LENGTH] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC C4_EXP_NORM_CONV THEN
  REWRITE_TAC[BITVAL_ODD];;

let P521_C4_IDX0 = time prove(c4_idx0_goal, C4_IDXR_TAC);;
let P521_C4_IDX1 = time prove(c4_idx1_goal, C4_IDXR_TAC);;
let P521_C4_IDX2 = time prove(c4_idx2_goal, C4_IDXR_TAC);;
let P521_C4_IDX3 = time prove(c4_idx3_goal, C4_IDXR_TAC);;

(* Lemmas for the digit loop. *)

let p521_c4_ctlbyte = new_definition
 `p521_c4_ctlbyte n k =
    if k < 64 then p521_comb_idx n (k MOD 16) ((k DIV 16 + 3) MOD 4) else 0`;;

let p521_c4_negbyte = new_definition
 `p521_c4_negbyte n k =
    if k < 64 /\ p521_comb_neg n (k MOD 16) ((k DIV 16 + 3) MOD 4)
    then 255 else 0`;;

let P521_C4_SHRD = prove
 (`!B a b c. b = a + 64 /\ c = a + 1
             ==> word_subword (word_join (word (B DIV 2 EXP b):int64)
                                         (word (B DIV 2 EXP a):int64):int128)
                              (1,64):int64 =
                 word(B DIV 2 EXP c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD;
              DIMINDEX_64; DIMINDEX_128; DIV_DIV; GSYM EXP_ADD] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `MIN 64 64 = 64`] THEN
  SUBGOAL_THEN `1 + k < 128` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    SUBGOAL_THEN `(1 + k) - 64 < 64` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let P521_C4_USHR = prove
 (`!B a c. B < 2 EXP (a + 64) /\ c = a + 1
           ==> word_ushr (word (B DIV 2 EXP a):int64) 1 = word(B DIV 2 EXP c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_USHR; BIT_WORD; DIMINDEX_64;
              DIV_DIV; GSYM EXP_ADD] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `k + 1 < 64` THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    SUBGOAL_THEN `B DIV 2 EXP ((a + 1) + k) = 0`
     (fun th -> REWRITE_TAC[th; ODD]) THEN
    SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    TRANS_TAC LTE_TRANS `2 EXP (a + 64)` THEN
    ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]);;

let P521_C4_COMB_B_BOUND = prove
 (`!n. p521_comb_b n < 2 EXP 528`,
  GEN_TAC THEN REWRITE_TAC[p521_comb_b; p521_comb_kodd] THEN
  MP_TAC(SPECL [`n:num`; `n_521`] MOD_LT_EQ) THEN
  REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let P521_C4_READ_BYTES64_SUB = prove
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

let P521_C4_WORD64_MOD =
  REWRITE_RULE[DIMINDEX_64] (INST_TYPE [`:64`,`:N`] WORD_MOD_SIZE);;

let P521_C4_BSEQ_STEP15 = prove
 (`!(a:int64) f s.
        read (memory :> bytes(a,15)) s = p521_c4_bseq f 15 /\
        read (memory :> bytes8 (word_add a (word 15))) s = word(f 15)
        ==> read (memory :> bytes(a,16)) s = p521_c4_bseq f 16`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`; `f:num->num`; `15`; `s:x86state`] P521_C4_BSEQ_STEP) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* Canonical stack addresses: word_add stackpointer (word (i + K)). *)

let C4_ADDR_CANON_CONV tm =
  match tm with
    Comb(Comb(Const("word_add",_),_),_) when type_of tm = `:int64` ->
      let th = REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] tm in
      (match rhs(concl th) with
         Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),e))
           when b = `stackpointer:int64` ->
           let th' = CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_NORMALIZE_CONV))) th in
           if rhs(concl th') = tm then failwith "C4_ADDR_CANON_CONV" else th'
       | _ -> failwith "C4_ADDR_CANON_CONV")
  | _ -> failwith "C4_ADDR_CANON_CONV";;

let C4_ADDR_CANON_TAC =
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV C4_ADDR_CANON_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV C4_ADDR_CANON_CONV);;

let c4_digloop_goal = `!pc tables stackpointer n res.
    nonoverlapping (word pc,LENGTH(p521_jscalarmulbase_tmc pc tables)) (word_add stackpointer (word 7728),160)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) (p521_jscalarmulbase_tmc pc tables) /\
          read RIP s = word(pc + 558) /\
          read RSP s = word_add stackpointer (word 128) /\
          read (memory :> bytes(word_add stackpointer (word 6336),72)) s = p521_comb_b n /\
          read (memory :> bytes64 (word_add stackpointer (word 7872))) s = res)
     (\s. read RIP s = word(pc + 1225) /\
          read (memory :> bytes128 (word_add stackpointer (word 7728))) s = p521_c4_vec (\j. p521_c4_ctlbyte n j) /\
          read (memory :> bytes128 (word_add stackpointer (word 7744))) s = p521_c4_vec (\j. p521_c4_ctlbyte n (16 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7752))) s = p521_c4_vec (\j. p521_c4_ctlbyte n (24 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7760))) s = p521_c4_vec (\j. p521_c4_ctlbyte n (32 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7768))) s = p521_c4_vec (\j. p521_c4_ctlbyte n (40 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7776))) s = p521_c4_vec (\j. p521_c4_ctlbyte n (48 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7784))) s = p521_c4_vec (\j. p521_c4_ctlbyte n (56 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7808))) s = p521_c4_vec (\j. p521_c4_negbyte n j) /\
          read (memory :> bytes128 (word_add stackpointer (word 7824))) s = p521_c4_vec (\j. p521_c4_negbyte n (16 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7832))) s = p521_c4_vec (\j. p521_c4_negbyte n (24 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7840))) s = p521_c4_vec (\j. p521_c4_negbyte n (32 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7848))) s = p521_c4_vec (\j. p521_c4_negbyte n (40 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7856))) s = p521_c4_vec (\j. p521_c4_negbyte n (48 + j)) /\
          read (memory :> bytes128 (word_add stackpointer (word 7864))) s = p521_c4_vec (\j. if j < 8 then p521_c4_negbyte n (56 + j) else val(res:int64) DIV 2 EXP (8 * (j - 8))))
     (MAYCHANGE [RIP; RAX; RCX; RDX; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add stackpointer (word 7728),144)])`;;
let c4_digloop_inv = `\i s.
  (read RSP s = word_add stackpointer (word 128) /\
   read RDI s = word_add stackpointer (word (i + 7728)) /\
   read RCX s = word i /\
   read R8 s = word(p521_comb_b n DIV 2 EXP (i)) /\
   read R9 s = word(p521_comb_b n DIV 2 EXP (64 + i)) /\
   read R10 s = word(p521_comb_b n DIV 2 EXP (128 + i)) /\
   read R11 s = word(p521_comb_b n DIV 2 EXP (192 + i)) /\
   read RBX s = word(p521_comb_b n DIV 2 EXP (256 + i)) /\
   read RBP s = word(p521_comb_b n DIV 2 EXP (320 + i)) /\
   read R12 s = word(p521_comb_b n DIV 2 EXP (384 + i)) /\
   read R13 s = word(p521_comb_b n DIV 2 EXP (448 + i)) /\
   read R14 s = word(p521_comb_b n DIV 2 EXP (512 + i)) /\
   read (memory :> bytes64 (word_add stackpointer (word 7792))) s = word 0 /\
   read (memory :> bytes64 (word_add stackpointer (word 7872))) s = res /\
   read (memory :> bytes(word_add stackpointer (word 7728),i)) s = p521_c4_bseq (\j. p521_comb_idx n j 3) i /\
   read (memory :> bytes(word_add stackpointer (word 7744),i)) s = p521_c4_bseq (\j. p521_comb_idx n j 0) i /\
   read (memory :> bytes(word_add stackpointer (word 7760),i)) s = p521_c4_bseq (\j. p521_comb_idx n j 1) i /\
   read (memory :> bytes(word_add stackpointer (word 7776),i)) s = p521_c4_bseq (\j. p521_comb_idx n j 2) i /\
   read (memory :> bytes(word_add stackpointer (word 7808),i)) s = p521_c4_bseq (\j. if p521_comb_top n j 3 then 0 else 255) i /\
   read (memory :> bytes(word_add stackpointer (word 7824),i)) s = p521_c4_bseq (\j. if p521_comb_top n j 0 then 0 else 255) i /\
   read (memory :> bytes(word_add stackpointer (word 7840),i)) s = p521_c4_bseq (\j. if p521_comb_top n j 1 then 0 else 255) i /\
   read (memory :> bytes(word_add stackpointer (word 7856),i)) s = p521_c4_bseq (\j. if p521_comb_top n j 2 then 0 else 255) i) /\
  (read ZF s <=> i = 16)`;;
let c4_digloop_pcs = (648, 1191, 1197);;

(* The digit loop (main code from `digits` to the table lea). *)

let P521_C4_BSEQ_16 = prove
 (`!f. p521_c4_bseq f 16 =
       p521_c4_bseq f 8 + 2 EXP 64 * p521_c4_bseq (\j. f(8 + j)) 8`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `16 = 8 + 8`; P521_C4_BSEQ_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P521_C4_BYTES64_BSEQ = prove
 (`!(a:int64) (w:int64) s.
        read (memory :> bytes64 a) s = w
        ==> read (memory :> bytes(a,8)) s =
            p521_c4_bseq (\j. val w DIV 2 EXP (8 * j)) 8`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P521_C4_BSEQ_OF_NUM; P521_C4_VAL_READ_BYTES64] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `8 * 8 = 64`] THEN
  REWRITE_TAC[ARITH_RULE `64 = 8 * 8`; READ_BYTES_BOUND]);;

let c4_rbytes k len sv =
  subst [mk_small_numeral k,`k:num`; mk_small_numeral len,`l:num`;
         mk_var(sv,`:x86state`),`s:x86state`]
   `read (memory :> bytes(word_add stackpointer (word k),l)) s`;;

(* The 9 words of B loaded from the 72 bytes at stackpointer + 6336 (s0). *)

let C4_BLOAD_TAC =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = c4_rbytes 6336 72 "s0"
    then MAP_EVERY (fun k ->
           MP_TAC(MATCH_MP P521_C4_READ_BYTES64_SUB
                   (CONJ th (ARITH_RULE(subst [mk_small_numeral k,`k:num`]
                                         `k + 8 <= 72`)))) THEN
           CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
           REWRITE_TAC[WORD_ADD_0; EXP; DIV_1; P521_C4_WORD64_MOD] THEN
           CONV_TAC(ONCE_DEPTH_CONV C4_ADDR_CANON_CONV) THEN DISCH_TAC)
         [0;8;16;24;32;40;48;56;64]
    else NO_TAC);;

(* One digit block (table m) as a big step from the loop invariant. *)

let c4_dig_insts =
  [`pc:num`; `tables:num`] @
  map (fun q -> let e = if q = 0 then `i:num`
                        else mk_binop `(+):num->num->num`
                               (mk_small_numeral(64*q)) `i:num` in
                subst [e,`e:num`] `word(p521_comb_b n DIV 2 EXP e):int64`) (0--8) @
  [`word_add stackpointer (word (i + 7728)):int64`];;

let C4_DIGSTEP_TAC m (asl,w) =
  let th = REWRITE_RULE
            [fst P521_JSCALARMULBASE_EXEC; SOME_FLAGS;
             el m [P521_C4_IDX0; P521_C4_IDX1; P521_C4_IDX2; P521_C4_IDX3]]
            (ISPECL c4_dig_insts (el m [C4_DIG0; C4_DIG1; C4_DIG2; C4_DIG3])) in
  let n = c4_state_num (asl,w) in
  (MP_TAC th THEN ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
   X86_BIGSTEP_TAC P521_JSCALARMULBASE_EXEC ("s"^string_of_int(n+1))) (asl,w);;

let C4_DIGCOUNT_TAC =
  UNDISCH_TAC `i < 16` THEN SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let C4_DIGFIN_TAC =
  C4_ADDR_CANON_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST
   [MATCH_MP_TAC P521_C4_SHRD THEN ARITH_TAC;
    MATCH_MP_TAC P521_C4_USHR THEN CONJ_TAC THENL
     [TRANS_TAC LTE_TRANS `2 EXP 528` THEN
      REWRITE_TAC[P521_C4_COMB_B_BOUND; LE_EXP] THEN ARITH_TAC;
      ARITH_TAC];
    MATCH_MP_TAC P521_C4_BSEQ_STEP THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      C4_ADDR_CANON_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC];
    C4_DIGCOUNT_TAC];;

(* After the loop. *)

let C4_NEGSPLIT_TAC sv k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = c4_rbytes k 16 sv then
      MP_TAC(MATCH_MP P521_C4_BSEQ_PREFIX (CONJ th (ARITH_RULE `15 <= 16`))) THEN
      MP_TAC(MATCH_MP P521_C4_BSEQ_BYTE (CONJ th (ARITH_RULE `15 < 16`))) THEN
      CONV_TAC(ONCE_DEPTH_CONV C4_ADDR_CANON_CONV) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REPEAT DISCH_TAC
    else NO_TAC);;

let C4_FUN_EQ_TAC =
  MATCH_MP_TAC P521_C4_BSEQ_EQ THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[p521_c4_ctlbyte; p521_c4_negbyte; p521_comb_neg; VAL_WORD_0; DIV_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COND_SWAP];;

let C4_VECFACTS_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 7728),16)) s5 =
    p521_c4_bseq (\j. p521_c4_ctlbyte n j) 16 /\
    read (memory :> bytes(word_add stackpointer (word 7744),16)) s5 =
    p521_c4_bseq (\j. p521_c4_ctlbyte n (16 + j)) 16 /\
    read (memory :> bytes(word_add stackpointer (word 7760),16)) s5 =
    p521_c4_bseq (\j. p521_c4_ctlbyte n (32 + j)) 16 /\
    read (memory :> bytes(word_add stackpointer (word 7776),16)) s5 =
    p521_c4_bseq (\j. p521_c4_ctlbyte n (48 + j)) 16 /\
    read (memory :> bytes(word_add stackpointer (word 7808),16)) s5 =
    p521_c4_bseq (\j. p521_c4_negbyte n j) 16 /\
    read (memory :> bytes(word_add stackpointer (word 7824),16)) s5 =
    p521_c4_bseq (\j. p521_c4_negbyte n (16 + j)) 16 /\
    read (memory :> bytes(word_add stackpointer (word 7840),16)) s5 =
    p521_c4_bseq (\j. p521_c4_negbyte n (32 + j)) 16 /\
    read (memory :> bytes(word_add stackpointer (word 7856),16)) s5 =
    p521_c4_bseq (\j. p521_c4_negbyte n (48 + j)) 16`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [ASM_REWRITE_TAC[] THEN C4_FUN_EQ_TAC THEN NO_TAC;
      MATCH_MP_TAC P521_C4_BSEQ_STEP15 THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN C4_FUN_EQ_TAC;
        C4_ADDR_CANON_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[p521_c4_negbyte; p521_comb_neg] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV]];
    ALL_TAC];;

let C4_HALVES_TAC sv =
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = c4_rbytes k 16 sv then
        MP_TAC(MATCH_MP P521_C4_BSEQ_HALVES th) THEN
        CONV_TAC(ONCE_DEPTH_CONV C4_ADDR_CANON_CONV) THEN STRIP_TAC
      else NO_TAC))
   [7728; 7744; 7760; 7776; 7808; 7824; 7840; 7856] THEN
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      let tm = subst [mk_small_numeral k,`k:num`; mk_var(sv,`:x86state`),`s:x86state`]
                `read (memory :> bytes64(word_add stackpointer (word k))) s` in
      if is_eq(concl th) && lhand(concl th) = tm then
        ASSUME_TAC(MATCH_MP P521_C4_BYTES64_BSEQ th)
      else NO_TAC)) [7792; 7872];;

let C4_WINDOW_TAC =
  REWRITE_TAC[P521_C4_READ_BYTES128; p521_c4_vec] THEN AP_TERM_TAC THEN
  REWRITE_TAC[P521_C4_BYTES_SPLIT8] THEN
  CONV_TAC(ONCE_DEPTH_CONV C4_ADDR_CANON_CONV) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [P521_C4_BSEQ_16] THEN
  BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN C4_FUN_EQ_TAC;;

let C4_DIGLOOP = time prove
 (c4_digloop_goal,
  let exec = P521_JSCALARMULBASE_EXEC in
  REWRITE_TAC[fst exec] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`; `tables:num`; `stackpointer:int64`;
                       `n:num`; `res:int64`] THEN
  DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_PUP_TAC `16` `pc + 648` `pc + 1191` c4_digloop_inv THEN
  REWRITE_TAC[ARITH_RULE `~(16 = 0)`] THEN REPEAT CONJ_TAC THENL
   [(*** The loads of B, the zero padding and the pointer ***)
    ENSURES_INIT_TAC "s0" THEN C4_BLOAD_TAC THEN
    X86_STEPS_TAC exec (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[ADD_CLAUSES; EXP; DIV_1; p521_c4_bseq;
                READ_MEMORY_BYTES_TRIVIAL] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];

    (*** One column: the four digit blocks, the shift of B, the counter ***)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY C4_DIGSTEP_TAC (0--3) THEN
    X86_STEPS_TAC exec (5--16) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN C4_DIGFIN_TAC;

    (*** The loop back ***)
    REPEAT STRIP_TAC THEN X86_SIM_TAC exec (1--1);

    (*** The top column's negations and the control windows ***)
    ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (C4_NEGSPLIT_TAC "s0") [7808; 7824; 7840; 7856] THEN
    X86_STEPS_TAC exec (1--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    C4_VECFACTS_TAC THEN C4_HALVES_TAC "s5" THEN
    REPEAT CONJ_TAC THEN C4_WINDOW_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lookups: a pass over the byte planes of a table selects the           *)
(* entries of up to 16 columns by vpshufb and transposes them.               *)
(* ------------------------------------------------------------------------- *)

let c4_xsel_ninstr = [(128,0),26; (128,1),26; (128,2),27; (128,3),27; (256,0),50; (256,1),50; (256,2),51; (256,3),51];;
let c4_row_ninstr = [128,27; 256,51];;

let p521_c4_chunk = new_definition
 `p521_c4_chunk (t:num) k :N word = word(t DIV 2 EXP (8 * k))`;;

let p521_c4_cb128 = new_definition
 `p521_c4_cb128 g (b:byte) = word_add (word_xor b (word(16 * g))) (word 112):byte`;;

let p521_c4_cv = new_definition
 `p521_c4_cv (f:byte->byte) (ctl:int128) =
    (word_join (usimd16 f ctl) (usimd16 f ctl):int256)`;;

let p521_c4_xsel = new_definition
 `p521_c4_xsel t k (ctl:int128) =
    usimd16 (\b:byte. p521_c4_chunk t (k + val b):byte) ctl`;;

let P521_C4_CB128_NUM = time prove
 (`!g. g < 8
       ==> !n. n < 128
               ==> (bit 7 (p521_c4_cb128 g (word n)) <=> ~(n DIV 16 = g)) /\
                   val(word_subword (p521_c4_cb128 g (word n)) (0,4):nybble) =
                   n MOD 16`,
  REWRITE_TAC[p521_c4_cb128] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  REWRITE_TAC[]);;

let P521_C4_CHUNK_SUBWORD = prove
 (`!t k j l. 8 * j + l <= dimindex(:N) /\ l = dimindex(:M)
     ==> word_subword (p521_c4_chunk t k:N word) (8 * j,l):M word =
         p521_c4_chunk t (k + j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_c4_chunk] THEN
  ASM_SIMP_TAC[WORD_SUBWORD_WORD] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  ASM_REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; LEFT_ADD_DISTRIB]);;

let P521_C4_WORD_EQ_BYTES128 = time prove
 (`!x y:int128.
     (word_subword x (0,8):byte) = word_subword y (0,8) /\
     (word_subword x (8,8):byte) = word_subword y (8,8) /\
     (word_subword x (16,8):byte) = word_subword y (16,8) /\
     (word_subword x (24,8):byte) = word_subword y (24,8) /\
     (word_subword x (32,8):byte) = word_subword y (32,8) /\
     (word_subword x (40,8):byte) = word_subword y (40,8) /\
     (word_subword x (48,8):byte) = word_subword y (48,8) /\
     (word_subword x (56,8):byte) = word_subword y (56,8) /\
     (word_subword x (64,8):byte) = word_subword y (64,8) /\
     (word_subword x (72,8):byte) = word_subword y (72,8) /\
     (word_subword x (80,8):byte) = word_subword y (80,8) /\
     (word_subword x (88,8):byte) = word_subword y (88,8) /\
     (word_subword x (96,8):byte) = word_subword y (96,8) /\
     (word_subword x (104,8):byte) = word_subword y (104,8) /\
     (word_subword x (112,8):byte) = word_subword y (112,8) /\
     (word_subword x (120,8):byte) = word_subword y (120,8)
     ==> x = y`,
  CONV_TAC WORD_BLAST);;

let P521_C4_OR8_COLLAPSE = time prove
 (`!d (x:byte).
     d < 8
     ==> word_or
          (word_or (word_or (word_or (if ~(d = 0) then word 0 else x)
                                     (if ~(d = 2) then word 0 else x))
                            (if ~(d = 4) then word 0 else x))
                   (if ~(d = 6) then word 0 else x))
          (word_or (word_or (word_or (if ~(d = 1) then word 0 else x)
                                     (if ~(d = 3) then word 0 else x))
                            (if ~(d = 5) then word 0 else x))
                   (if ~(d = 7) then word 0 else x)) = x`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_OR_0]);;

let P521_C4_ZX_ZX = prove
 (`!x:int128. word_zx (word_zx x:int256):int128 = x`, CONV_TAC WORD_BLAST);;

let P521_C4_CV_ZX = prove
 (`!f c. word_zx (p521_c4_cv f c):int128 = usimd16 f c`,
  REWRITE_TAC[p521_c4_cv] THEN
  SUBGOAL_THEN `!x:int128 y:int128. word_zx(word_join x y:int256):int128 = y`
   (fun th -> REWRITE_TAC[th]) THEN CONV_TAC WORD_BLAST);;

let P521_C4_USIMD16_BYTES =
  let mk k =
    let p = mk_small_numeral(8 * k) in
    let t1 = subst [p,`p:num`]
     `!f c. word_subword (usimd16 (f:byte->byte) c:int128) (p,8):byte =
            f (word_subword c (p,8))`
    and t2 = subst [p,`p:num`]
     `!f c. word_subword (usimd16 (f:byte->byte) c:int128) (p,4):nybble =
            word_subword (f (word_subword c (p,8)):byte) (0,4)` in
    let tac = REPEAT GEN_TAC THEN REWRITE_TAC[usimd16; usimd8; usimd4; usimd2] THEN
              CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
              CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC in
    [prove(t1,tac); prove(t2,tac)] in
  flat (map mk (0--15));;

let P521_C4_CB128 = prove
 (`!g b. g < 8 /\ val b < 128
         ==> (bit 7 (p521_c4_cb128 g b) <=> ~(val b DIV 16 = g)) /\
             val(word_subword (p521_c4_cb128 g b) (0,4):nybble) = val b MOD 16`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:num`; `val(b:byte)`] (REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM]
     P521_C4_CB128_NUM)) THEN
  ASM_REWRITE_TAC[WORD_VAL]);;

let P521_C4_CHUNK_BYTE128 = prove
 (`!t k b. word_subword (p521_c4_chunk t k:int128) (8 * (val(b:byte) MOD 16),8):byte =
           p521_c4_chunk t (k + val b MOD 16)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC P521_C4_CHUNK_SUBWORD THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_128] THEN
  MP_TAC(SPECL [`val(b:byte)`; `16`] MOD_LT_EQ) THEN ARITH_TAC);;

let P521_C4_VAL_DIV16_8 = prove
 (`!b:byte. val b < 128 ==> val b DIV 16 < 8`, GEN_TAC THEN ARITH_TAC);;

let P521_C4_READ_CHUNK = prove
 (`(!a n t s k.
      read (memory :> bytes(a,n)) s = t /\ k + 32 <= n
      ==> read (memory :> bytes256 (word_add a (word k))) s =
          p521_c4_chunk t k) /\
   (!a n t s k.
      read (memory :> bytes(a,n)) s = t /\ k + 16 <= n
      ==> read (memory :> bytes128 (word_add a (word k))) s =
          p521_c4_chunk t k)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_c4_chunk] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_256; DIMINDEX_128] THEN
  REWRITE_TAC[bytes256; bytes128; READ_COMPONENT_COMPOSE; asword;
              through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`; ARITH_RULE `128 = 8 * 16`;
              READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let C4_READS_TAC big nb ks =
  let th = (if big then CONJUNCT1 else CONJUNCT2) P521_C4_READ_CHUNK in
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(tab,n)) s0 = t`) (concl wth)
      then let ith = SPECL [`tab:int64`; mk_small_numeral nb; `t:num`;
                            `s0:x86state`; mk_small_numeral k] th in
           let ith = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) ith in
           let rth = MP (REWRITE_RULE[] ith) wth in
           ASSUME_TAC rth THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] rth) else ALL_TAC)
      else NO_TAC)) ks;;


let p521_c4_gnorm g kk c =
  let num = mk_small_numeral in
  let tm = subst [num g,`g:num`; num kk,`kk:num`; num c,`c:num`]
   `!b t. (if ~(val(b:byte) DIV 16 = g) then word 0
           else p521_c4_chunk t (kk + val b MOD 16):byte) =
          (if ~(val b DIV 16 = g) then word 0 else p521_c4_chunk t (c + val b))` in
  prove(tm, REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
            AP_TERM_TAC THEN
            MP_TAC(SPECL [`val(b:byte)`; `16`] DIVISION) THEN
            REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC);;


let P521_C4_CV_BYTES =
  let mk k =
    let p = mk_small_numeral(8 * k) and q = mk_small_numeral(8 * (k mod 16)) in
    let t1 = subst [p,`p:num`; q,`q:num`]
     `!f c. word_subword (p521_c4_cv (f:byte->byte) c) (p,8):byte =
            f (word_subword c (q,8))`
    and t2 = subst [p,`p:num`; q,`q:num`]
     `!f c. word_subword (p521_c4_cv (f:byte->byte) c) (p,4):nybble =
            word_subword (f (word_subword c (q,8)):byte) (0,4)` in
    let tac = REPEAT GEN_TAC THEN
              REWRITE_TAC[p521_c4_cv; usimd16; usimd8; usimd4; usimd2] THEN
              CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
              CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC in
    [prove(t1,tac); prove(t2,tac)] in
  flat (map mk (0--31));;


let P521_C4_WORD_EQ_BYTES256 = time prove
 (`!x y:int256.
     (word_subword x (0,8):byte) = word_subword y (0,8) /\
     (word_subword x (8,8):byte) = word_subword y (8,8) /\
     (word_subword x (16,8):byte) = word_subword y (16,8) /\
     (word_subword x (24,8):byte) = word_subword y (24,8) /\
     (word_subword x (32,8):byte) = word_subword y (32,8) /\
     (word_subword x (40,8):byte) = word_subword y (40,8) /\
     (word_subword x (48,8):byte) = word_subword y (48,8) /\
     (word_subword x (56,8):byte) = word_subword y (56,8) /\
     (word_subword x (64,8):byte) = word_subword y (64,8) /\
     (word_subword x (72,8):byte) = word_subword y (72,8) /\
     (word_subword x (80,8):byte) = word_subword y (80,8) /\
     (word_subword x (88,8):byte) = word_subword y (88,8) /\
     (word_subword x (96,8):byte) = word_subword y (96,8) /\
     (word_subword x (104,8):byte) = word_subword y (104,8) /\
     (word_subword x (112,8):byte) = word_subword y (112,8) /\
     (word_subword x (120,8):byte) = word_subword y (120,8) /\
     (word_subword x (128,8):byte) = word_subword y (128,8) /\
     (word_subword x (136,8):byte) = word_subword y (136,8) /\
     (word_subword x (144,8):byte) = word_subword y (144,8) /\
     (word_subword x (152,8):byte) = word_subword y (152,8) /\
     (word_subword x (160,8):byte) = word_subword y (160,8) /\
     (word_subword x (168,8):byte) = word_subword y (168,8) /\
     (word_subword x (176,8):byte) = word_subword y (176,8) /\
     (word_subword x (184,8):byte) = word_subword y (184,8) /\
     (word_subword x (192,8):byte) = word_subword y (192,8) /\
     (word_subword x (200,8):byte) = word_subword y (200,8) /\
     (word_subword x (208,8):byte) = word_subword y (208,8) /\
     (word_subword x (216,8):byte) = word_subword y (216,8) /\
     (word_subword x (224,8):byte) = word_subword y (224,8) /\
     (word_subword x (232,8):byte) = word_subword y (232,8) /\
     (word_subword x (240,8):byte) = word_subword y (240,8) /\
     (word_subword x (248,8):byte) = word_subword y (248,8)
     ==> x = y`,
  CONV_TAC WORD_BLAST);;


let p521_c4_cb256lo = new_definition
 `p521_c4_cb256lo g (b:byte) =
    word_or (word_add (word_xor (word_and b (word 127)) (word(16 * g))) (word 112))
            (word_and b (word 128)):byte`;;
let p521_c4_cb256hi = new_definition
 `p521_c4_cb256hi g (b:byte) =
    word_or (word_add (word_xor (word_and b (word 127)) (word(16 * g))) (word 112))
            (word_xor (word_and b (word 128)) (word 128)):byte`;;

let P521_C4_CB256_NUM = time prove
 (`!g. g < 8
       ==> !n. n < 256
               ==> (bit 7 (p521_c4_cb256lo g (word n)) <=> ~(n DIV 16 = g)) /\
                   val(word_subword (p521_c4_cb256lo g (word n)) (0,4):nybble) =
                   n MOD 16 /\
                   (bit 7 (p521_c4_cb256hi g (word n)) <=> ~(n DIV 16 = 8 + g)) /\
                   val(word_subword (p521_c4_cb256hi g (word n)) (0,4):nybble) =
                   n MOD 16`,
  REWRITE_TAC[p521_c4_cb256lo; p521_c4_cb256hi] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  REWRITE_TAC[]);;

let P521_C4_CB256 = prove
 (`!g b. g < 8
         ==> (bit 7 (p521_c4_cb256lo g b) <=> ~(val b DIV 16 = g)) /\
             val(word_subword (p521_c4_cb256lo g b) (0,4):nybble) = val b MOD 16 /\
             (bit 7 (p521_c4_cb256hi g b) <=> ~(val b DIV 16 = 8 + g)) /\
             val(word_subword (p521_c4_cb256hi g b) (0,4):nybble) = val b MOD 16`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`g:num`; `val(b:byte)`] (REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM]
     P521_C4_CB256_NUM)) THEN
  ASM_REWRITE_TAC[WORD_VAL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let P521_C4_OR16_COLLAPSE = time prove
 (`!d (x:byte).
     d < 16
     ==> word_or
          (word_or (word_or (word_or (word_or (word_or (word_or (word_or
            (if ~(d = 0) then word 0 else x) (if ~(d = 2) then word 0 else x))
            (if ~(d = 4) then word 0 else x)) (if ~(d = 6) then word 0 else x))
            (if ~(d = 8) then word 0 else x)) (if ~(d = 10) then word 0 else x))
            (if ~(d = 12) then word 0 else x)) (if ~(d = 14) then word 0 else x))
          (word_or (word_or (word_or (word_or (word_or (word_or (word_or
            (if ~(d = 1) then word 0 else x) (if ~(d = 3) then word 0 else x))
            (if ~(d = 5) then word 0 else x)) (if ~(d = 7) then word 0 else x))
            (if ~(d = 9) then word 0 else x)) (if ~(d = 11) then word 0 else x))
            (if ~(d = 13) then word 0 else x)) (if ~(d = 15) then word 0 else x)) = x`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_OR_0]);;

let P521_C4_VAL_DIV16_16 = prove
 (`!b:byte. val b DIV 16 < 16`,
  GEN_TAC THEN MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let C4_BYTE_NORM_CONV =
  let rwc = GEN_REWRITE_CONV I ([WORD_SUBWORD_OR; WORD_SUBWORD_XOR; WORD_SUBWORD_AND;
                                 COND_CLAUSES] @
                                P521_C4_CV_BYTES @ P521_C4_USIMD16_BYTES) in
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC rwc ORELSEC
                  WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let C4_WORD_EQ_TAC defs =
  W(fun (asl,w) ->
    let ty = type_of(lhs w) in
    let th = if ty = `:int256` then P521_C4_WORD_EQ_BYTES256
             else if ty = `:int128` then P521_C4_WORD_EQ_BYTES128
             else failwith "C4_WORD_EQ_TAC" in
    MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    CONV_TAC(BINOP_CONV C4_BYTE_NORM_CONV) THEN
    REWRITE_TAC defs THEN CONV_TAC NUM_REDUCE_CONV);;


let C4_ZX_ZX_128 = prove(`!x:int128. word_zx(word_zx x:int256):int128 = x`, CONV_TAC WORD_BLAST);;
let C4_ZX_ZX_256 = prove(`!x:int256. word_zx(word_zx x:(512)word):int256 = x`, CONV_TAC WORD_BLAST);;
let C4_ZX_ZX_128_512 = prove(`!x:int128. word_zx(word_zx x:(512)word):int128 = x`, CONV_TAC WORD_BLAST);;

let C4_VALUE_NORM_CONV =
  let rwc = GEN_REWRITE_CONV I ([WORD_SUBWORD_OR; WORD_SUBWORD_XOR; WORD_SUBWORD_AND;
                                 COND_CLAUSES; C4_ZX_ZX_128; C4_ZX_ZX_256; C4_ZX_ZX_128_512;
                                 WORD_ZX_TRIVIAL] @
                                P521_C4_CV_BYTES @ P521_C4_USIMD16_BYTES) in
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC rwc ORELSEC
                  WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let c4_is_vreg_fact tm =
  match tm with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(r,_)),_)),_) ->
      String.length r >= 3 &&
      (let p = String.sub r 0 3 in p = "XMM" || p = "YMM" || p = "ZMM")
  | _ -> false;;

let C4_NORM_VREGS_TAC =
  RULE_ASSUM_TAC(fun th ->
    if c4_is_vreg_fact (concl th) then CONV_RULE(RAND_CONV C4_VALUE_NORM_CONV) th
    else th);;

let C4_NSTEPS_TAC execth ns =
  MAP_EVERY (fun k -> X86_STEPS_TAC execth [k] THEN C4_NORM_VREGS_TAC) ns;;


let p521_c4_tcol = new_definition
 `p521_c4_tcol (R:num->N word) c = (word_join (word_join (word_join (word_join (word_subword ((R:num->N word) 15) (8 * c,8):byte) (word_subword ((R:num->N word) 14) (8 * c,8):byte):(16)word) (word_join (word_subword ((R:num->N word) 13) (8 * c,8):byte) (word_subword ((R:num->N word) 12) (8 * c,8):byte):(16)word):(32)word) (word_join (word_join (word_subword ((R:num->N word) 11) (8 * c,8):byte) (word_subword ((R:num->N word) 10) (8 * c,8):byte):(16)word) (word_join (word_subword ((R:num->N word) 9) (8 * c,8):byte) (word_subword ((R:num->N word) 8) (8 * c,8):byte):(16)word):(32)word):(64)word) (word_join (word_join (word_join (word_subword ((R:num->N word) 7) (8 * c,8):byte) (word_subword ((R:num->N word) 6) (8 * c,8):byte):(16)word) (word_join (word_subword ((R:num->N word) 5) (8 * c,8):byte) (word_subword ((R:num->N word) 4) (8 * c,8):byte):(16)word):(32)word) (word_join (word_join (word_subword ((R:num->N word) 3) (8 * c,8):byte) (word_subword ((R:num->N word) 2) (8 * c,8):byte):(16)word) (word_join (word_subword ((R:num->N word) 1) (8 * c,8):byte) (word_subword ((R:num->N word) 0) (8 * c,8):byte):(16)word):(32)word):(64)word):int128)`;;

let p521_c4_ysel = new_definition
 `p521_c4_ysel t ro (ctl:int128) (neg:int128) =
    (word_join
      (word_xor (usimd16 (\b:byte. p521_c4_chunk t
                    (ro + 32 * (val b DIV 16) + 16 + val b MOD 16):byte) ctl) neg)
      (usimd16 (\b:byte. p521_c4_chunk t
                    (ro + 32 * (val b DIV 16) + val b MOD 16):byte) ctl):int256)`;;

let C4_READS_O_TAC big nb rot ks =
  let th = (if big then CONJUNCT1 else CONJUNCT2) P521_C4_READ_CHUNK in
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(tab,n)) s0 = t`) (concl wth)
      then FIRST_ASSUM(fun bth ->
        if is_binary "<=" (concl bth) && free_in rot (concl bth) then
          let kt = if k = 0 then rot else mk_binop `(+):num->num->num` rot (mk_small_numeral k) in
          let ith = SPECL [`tab:int64`; mk_small_numeral nb; `t:num`;
                           `s0:x86state`; kt] th in
          let bnd = rand(lhand(concl ith)) in
          let bth' = MP (ARITH_RULE(mk_imp(concl bth, bnd))) bth in
          let rth = MP ith (CONJ wth bth') in
          ASSUME_TAC rth THEN
          (if k = 0 then ALL_TAC else ALL_TAC)
        else NO_TAC)
      else NO_TAC)) ks;;


let P521_C4_CHUNK_LO128 = prove
 (`!t k. word_subword (p521_c4_chunk t k:int256) (0,128):int128 = p521_c4_chunk t k`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`t:num`; `k:num`; `0`; `128`] (INST_TYPE [`:256`,`:N`; `:128`,`:M`]
    P521_C4_CHUNK_SUBWORD)) THEN
  REWRITE_TAC[DIMINDEX_128; DIMINDEX_256; ADD_CLAUSES; MULT_CLAUSES] THEN ARITH_TAC);;

let P521_C4_CHUNK_HI128 = prove
 (`!t k. word_subword (p521_c4_chunk t k:int256) (128,128):int128 =
         p521_c4_chunk t (k + 16)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`t:num`; `k:num`; `16`; `128`] (INST_TYPE [`:256`,`:N`; `:128`,`:M`]
    P521_C4_CHUNK_SUBWORD)) THEN
  REWRITE_TAC[DIMINDEX_128; DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the group normalization for the ymm rows: group g, half d (0 or 16) *)
let p521_c4_ynorm g d =
  let k = 32 * g in
  let lhs_off =
    if d = 0 then
      (if k = 0 then `ro + val(b:byte) MOD 16`
       else subst [mk_small_numeral k,`k:num`] `ro + k + val(b:byte) MOD 16`)
    else
      (if k = 0 then `ro + 16 + val(b:byte) MOD 16`
       else subst [mk_small_numeral k,`k:num`] `ro + k + 16 + val(b:byte) MOD 16`) in
  let rhs_off = if d = 0 then `ro + 32 * val(b:byte) DIV 16 + val(b:byte) MOD 16`
                else `ro + 32 * val(b:byte) DIV 16 + 16 + val(b:byte) MOD 16` in
  let body = subst [mk_small_numeral g,`g:num`; lhs_off,`x:num`; rhs_off,`y:num`]
   `(if ~(val(b:byte) DIV 16 = g) then word 0
     else p521_c4_chunk t x:byte) =
    (if ~(val(b:byte) DIV 16 = g) then word 0 else p521_c4_chunk t y)` in
  let tm = list_mk_forall([`b:byte`; `t:num`; `ro:num`], body) in
  prove(tm, REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
            AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[] THEN
            DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC);;

let C4_ROW_TAC n =
  let g = n / 16 in
  let ni = assoc n c4_row_ninstr in
  let yn = flat(map (fun gg -> [p521_c4_ynorm gg 0; p521_c4_ynorm gg 16]) (0--(g-1))) in
  let bound_tac =
    if n = 128 then
      FIRST_X_ASSUM(fun th ->
        if can (term_match [] `!c. c < 16 ==> P c`) (concl th) then
          MAP_EVERY (fun k -> ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV
             (MP (SPEC (mk_small_numeral k) th)
                 (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
                    (mk_small_numeral k) `16`)))))) (0--15)
        else NO_TAC)
    else ALL_TAC in
  let cb_tac = if n = 128 then ASM_SIMP_TAC[P521_C4_CB128; ARITH]
               else SIMP_TAC[P521_C4_CB256; ARITH] in
  let or_tac = if n = 128 then ASM_SIMP_TAC[P521_C4_OR8_COLLAPSE; P521_C4_VAL_DIV16_8]
               else SIMP_TAC[P521_C4_OR16_COLLAPSE; P521_C4_VAL_DIV16_16] in
  REWRITE_TAC[fst P521_JSCALARMULBASE_ROUTINES_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  C4_READS_O_TAC true (132 * n) `ro:num` (map (fun gg -> 32 * gg) (0--(g-1))) THEN
  C4_NSTEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p521_c4_ysel] THEN bound_tac THEN
  MATCH_MP_TAC P521_C4_WORD_EQ_BYTES256 THEN REPEAT CONJ_TAC THEN
  CONV_TAC(BINOP_CONV C4_VALUE_NORM_CONV) THEN BETA_TAC THEN
  cb_tac THEN
  REWRITE_TAC[P521_C4_CHUNK_LO128; P521_C4_CHUNK_HI128; WORD_XOR_0] THEN
  REWRITE_TAC[P521_C4_CHUNK_BYTE128] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC yn THEN or_tac;;

let C4_XSEL_TAC n qi =
  let g = n / 16 in let k0 = 16 * g * qi in
  let ni = assoc (n,qi) c4_xsel_ninstr in
  let gn = map (fun gg -> p521_c4_gnorm gg (k0 + 16 * gg) k0) (0--(g-1)) in
  let bound_tac =
    if n = 128 then
      FIRST_X_ASSUM(fun th ->
        if can (term_match [] `!c. c < 16 ==> P c`) (concl th) then
          MAP_EVERY (fun k -> ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV
             (MP (SPEC (mk_small_numeral k) th)
                 (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
                    (mk_small_numeral k) `16`)))))) (0--15)
        else NO_TAC)
    else ALL_TAC in
  let cb_tac = if n = 128 then ASM_SIMP_TAC[P521_C4_CB128; ARITH]
               else SIMP_TAC[P521_C4_CB256; ARITH] in
  let or_tac = if n = 128 then ASM_SIMP_TAC[P521_C4_OR8_COLLAPSE; P521_C4_VAL_DIV16_8]
               else SIMP_TAC[P521_C4_OR16_COLLAPSE; P521_C4_VAL_DIV16_16] in
  REWRITE_TAC[fst P521_JSCALARMULBASE_ROUTINES_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  C4_READS_TAC false (132 * n) (map (fun gg -> k0 + 16 * gg) (0--(g-1))) THEN
  C4_NSTEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p521_c4_xsel] THEN bound_tac THEN
  MATCH_MP_TAC P521_C4_WORD_EQ_BYTES128 THEN REPEAT CONJ_TAC THEN
  CONV_TAC(BINOP_CONV C4_BYTE_NORM_CONV) THEN BETA_TAC THEN
  cb_tac THEN REWRITE_TAC[P521_C4_ZX_ZX; P521_C4_CHUNK_BYTE128] THEN
  REWRITE_TAC gn THEN or_tac;;


let C4_XTR_TAC n =
  let ni = if n = 128 then 140 else 208 in
  REWRITE_TAC[fst P521_JSCALARMULBASE_ROUTINES_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  C4_NSTEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p521_c4_tcol] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN C4_WORD_EQ_TAC [];;

let C4_CTL_TAC n =
  let ni = if n = 128 then 18 else 61 in
  let defs = if n = 128 then [p521_c4_cb128] else [p521_c4_cb256lo; p521_c4_cb256hi] in
  REWRITE_TAC[fst P521_JSCALARMULBASE_ROUTINES_EXEC] THEN REPEAT GEN_TAC THEN
  (if n = 128 then ALL_TAC else STRIP_TAC) THEN ENSURES_INIT_TAC "s0" THEN
  C4_NSTEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN C4_WORD_EQ_TAC defs;;

let p521_c4_xblk = new_definition
 `p521_c4_xblk t N e k = (word_join (word_join (word_join (word_join (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 15) + 32 * (e DIV 16) + e MOD 16):byte) (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 14) + 32 * (e DIV 16) + e MOD 16):byte):(16)word) (word_join (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 13) + 32 * (e DIV 16) + e MOD 16):byte) (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 12) + 32 * (e DIV 16) + e MOD 16):byte):(16)word):(32)word) (word_join (word_join (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 11) + 32 * (e DIV 16) + e MOD 16):byte) (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 10) + 32 * (e DIV 16) + e MOD 16):byte):(16)word) (word_join (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 9) + 32 * (e DIV 16) + e MOD 16):byte) (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 8) + 32 * (e DIV 16) + e MOD 16):byte):(16)word):(32)word):(64)word) (word_join (word_join (word_join (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 7) + 32 * (e DIV 16) + e MOD 16):byte) (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 6) + 32 * (e DIV 16) + e MOD 16):byte):(16)word) (word_join (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 5) + 32 * (e DIV 16) + e MOD 16):byte) (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 4) + 32 * (e DIV 16) + e MOD 16):byte):(16)word):(32)word) (word_join (word_join (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 3) + 32 * (e DIV 16) + e MOD 16):byte) (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 2) + 32 * (e DIV 16) + e MOD 16):byte):(16)word) (word_join (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 1) + 32 * (e DIV 16) + e MOD 16):byte) (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 0) + 32 * (e DIV 16) + e MOD 16):byte):(16)word):(32)word):(64)word):int128)`;;

let p521_c4_yblk = new_definition
 `p521_c4_yblk t N e n k = (word_join (word_join (word_join (word_join (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 15) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte) (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 14) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte):(16)word) (word_join (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 13) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte) (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 12) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte):(16)word):(32)word) (word_join (word_join (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 11) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte) (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 10) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte):(16)word) (word_join (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 9) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte) (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 8) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte):(16)word):(32)word):(64)word) (word_join (word_join (word_join (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 7) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte) (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 6) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte):(16)word) (word_join (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 5) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte) (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 4) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte):(16)word):(32)word) (word_join (word_join (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 3) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte) (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 2) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte):(16)word) (word_join (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 1) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte) (word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + 0) + 32 * (e DIV 16) + 16 + e MOD 16)) n:byte):(16)word):(32)word):(64)word):int128)`;;

let p521_c4_xw8 = new_definition
 `p521_c4_xw8 t N e = (word_join (word_join (word_join (word 0:byte) (word 0:byte):(16)word) (word_join (word 0:byte) (word 0:byte):(16)word):(32)word) (word_join (word_join (word 0:byte) (word 0:byte):(16)word) (word_join (p521_c4_chunk t (16 * (N DIV 16) + e):byte) (p521_c4_chunk t e:byte):(16)word):(32)word):int64)`;;

let p521_c4_yw8 = new_definition
 `p521_c4_yw8 t N e n = (word_join (word_join (word_join (word 0:byte) (word 0:byte):(16)word) (word_join (word 0:byte) (word 0:byte):(16)word):(32)word) (word_join (word_join (word 0:byte) (word 0:byte):(16)word) (word_join (word_xor (p521_c4_chunk t (48 * (N DIV 16) + e)) (word_and n (word 1)):byte) (word_xor (p521_c4_chunk t (32 * (N DIV 16) + e)) n:byte):(16)word):(32)word):int64)`;;

let p521_c4_lx = new_definition
 `p521_c4_lx t N e =
    val(p521_c4_xblk t N e 0) + 2 EXP 128 * val(p521_c4_xblk t N e 1) +
    2 EXP 256 * val(p521_c4_xblk t N e 2) + 2 EXP 384 * val(p521_c4_xblk t N e 3) +
    2 EXP 512 * val(p521_c4_xw8 t N e)`;;

let p521_c4_ly = new_definition
 `p521_c4_ly t N e n =
    val(p521_c4_yblk t N e n 0) + 2 EXP 128 * val(p521_c4_yblk t N e n 1) +
    2 EXP 256 * val(p521_c4_yblk t N e n 2) + 2 EXP 384 * val(p521_c4_yblk t N e n 3) +
    2 EXP 512 * val(p521_c4_yw8 t N e n)`;;

let c4_ctl128_goal = `!pc stackpointer ctlp ctlw cst.
     ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 5366) /\
           read RSP s = stackpointer /\
           read RDX s = ctlp /\ read RAX s = cst /\
           read (memory :> bytes128 ctlp) s = ctlw /\
           read (memory :> bytes256 cst) s = word 0 /\
           read (memory :> bytes256 (word_add cst (word 32))) s = word 7265385991361016183439748078976496179028704920197054998554201349516117938192 /\
           read (memory :> bytes256 (word_add cst (word 64))) s = word 14530771982722032366879496157952992358057409840394109997108402699032235876384 /\
           read (memory :> bytes256 (word_add cst (word 96))) s = word 21796157974083048550319244236929488537086114760591164995662604048548353814576 /\
           read (memory :> bytes256 (word_add cst (word 128))) s = word 29061543965444064733758992315905984716114819680788219994216805398064471752768 /\
           read (memory :> bytes256 (word_add cst (word 160))) s = word 36326929956805080917198740394882480895143524600985274992771006747580589690960 /\
           read (memory :> bytes256 (word_add cst (word 192))) s = word 43592315948166097100638488473858977074172229521182329991325208097096707629152 /\
           read (memory :> bytes256 (word_add cst (word 224))) s = word 50857701939527113284078236552835473253200934441379384989879409446612825567344 /\
           read (memory :> bytes256 (word_add cst (word 256))) s = word 50857701939527113284078236552835473253200934441379384989879409446612825567344)
      (\s. read RIP s = word(pc + 5491) /\
           read YMM8 s = p521_c4_cv (p521_c4_cb128 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb128 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb128 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb128 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb128 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb128 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb128 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb128 7) ctlw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
       MAYCHANGE [events])`;;
let c4_ctl256_goal = `!pc stackpointer ctlp ctlw cst.
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc)
                   (word_add stackpointer (word 6216),256) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6216),256)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 8196) /\
           read RSP s = stackpointer /\
           read RDX s = ctlp /\ read RAX s = cst /\
           read (memory :> bytes128 ctlp) s = ctlw /\
           read (memory :> bytes256 cst) s = word 0 /\
           read (memory :> bytes256 (word_add cst (word 32))) s = word 7265385991361016183439748078976496179028704920197054998554201349516117938192 /\
           read (memory :> bytes256 (word_add cst (word 64))) s = word 14530771982722032366879496157952992358057409840394109997108402699032235876384 /\
           read (memory :> bytes256 (word_add cst (word 96))) s = word 21796157974083048550319244236929488537086114760591164995662604048548353814576 /\
           read (memory :> bytes256 (word_add cst (word 128))) s = word 29061543965444064733758992315905984716114819680788219994216805398064471752768 /\
           read (memory :> bytes256 (word_add cst (word 160))) s = word 36326929956805080917198740394882480895143524600985274992771006747580589690960 /\
           read (memory :> bytes256 (word_add cst (word 192))) s = word 43592315948166097100638488473858977074172229521182329991325208097096707629152 /\
           read (memory :> bytes256 (word_add cst (word 224))) s = word 50857701939527113284078236552835473253200934441379384989879409446612825567344 /\
           read (memory :> bytes256 (word_add cst (word 256))) s = word 50857701939527113284078236552835473253200934441379384989879409446612825567344 /\
           read (memory :> bytes256 (word_add cst (word 288))) s = word 57669001306428065956053000376875938421040345304064124051023973211784186134399 /\
           read (memory :> bytes256 (word_add cst (word 320))) s = word 58123087930888129467517984631811969432229639361576439988433610796128943505536)
      (\s. read RIP s = word(pc + 8596) /\
           read YMM8 s = p521_c4_cv (p521_c4_cb256lo 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb256lo 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb256lo 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb256lo 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb256lo 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb256lo 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb256lo 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb256lo 7) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6216))) s = p521_c4_cv (p521_c4_cb256hi 0) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6248))) s = p521_c4_cv (p521_c4_cb256hi 1) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6280))) s = p521_c4_cv (p521_c4_cb256hi 2) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6312))) s = p521_c4_cv (p521_c4_cb256hi 3) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6344))) s = p521_c4_cv (p521_c4_cb256hi 4) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6376))) s = p521_c4_cv (p521_c4_cb256hi 5) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6408))) s = p521_c4_cv (p521_c4_cb256hi 6) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6440))) s = p521_c4_cv (p521_c4_cb256hi 7) ctlw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13;
                  ZMM14; ZMM15] ,,
       MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6216),256)])`;;
let c4_xsel128_0_goal = `!pc stackpointer tab t ctlw.
     (!c. c < 16 ==> val(word_subword ctlw (8 * c,8):byte) < 128) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6728),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 5621) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,16896)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb128 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb128 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb128 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb128 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb128 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb128 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb128 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb128 7) ctlw)
      (\s. read RIP s = word(pc + 5745) /\
           read (memory :> bytes128 (word_add stackpointer (word 6728))) s =
           p521_c4_xsel t 0 ctlw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 6728))] ,,
       MAYCHANGE [events])`;;
let c4_xsel128_1_goal = `!pc stackpointer tab t ctlw.
     (!c. c < 16 ==> val(word_subword ctlw (8 * c,8):byte) < 128) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6744),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 5745) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,16896)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb128 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb128 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb128 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb128 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb128 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb128 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb128 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb128 7) ctlw)
      (\s. read RIP s = word(pc + 5894) /\
           read (memory :> bytes128 (word_add stackpointer (word 6744))) s =
           p521_c4_xsel t 128 ctlw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 6744))] ,,
       MAYCHANGE [events])`;;
let c4_xsel128_2_goal = `!pc stackpointer tab t ctlw negw.
     (!c. c < 16 ==> val(word_subword ctlw (8 * c,8):byte) < 128) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6856),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 5894) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,16896)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb128 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb128 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb128 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb128 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb128 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb128 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb128 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb128 7) ctlw /\
           read YMM4 s = word_zx negw)
      (\s. read RIP s = word(pc + 6047) /\
           read (memory :> bytes128 (word_add stackpointer (word 6856))) s =
           word_xor (p521_c4_xsel t 256 ctlw) negw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 6856))] ,,
       MAYCHANGE [events])`;;
let c4_xsel128_3_goal = `!pc stackpointer tab t ctlw m5.
     (!c. c < 16 ==> val(word_subword ctlw (8 * c,8):byte) < 128) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6872),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 6047) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,16896)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb128 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb128 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb128 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb128 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb128 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb128 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb128 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb128 7) ctlw /\
           read YMM5 s = word_zx m5)
      (\s. read RIP s = word(pc + 6200) /\
           read (memory :> bytes128 (word_add stackpointer (word 6872))) s =
           word_xor (p521_c4_xsel t 384 ctlw) m5)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 6872))] ,,
       MAYCHANGE [events])`;;
let c4_xsel256_0_goal = `!pc stackpointer tab t ctlw.
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6728),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 8726) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,33792)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb256lo 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb256lo 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb256lo 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb256lo 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb256lo 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb256lo 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb256lo 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb256lo 7) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6216))) s = usimd16 (p521_c4_cb256hi 0) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6248))) s = usimd16 (p521_c4_cb256hi 1) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6280))) s = usimd16 (p521_c4_cb256hi 2) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6312))) s = usimd16 (p521_c4_cb256hi 3) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6344))) s = usimd16 (p521_c4_cb256hi 4) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6376))) s = usimd16 (p521_c4_cb256hi 5) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6408))) s = usimd16 (p521_c4_cb256hi 6) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6440))) s = usimd16 (p521_c4_cb256hi 7) ctlw)
      (\s. read RIP s = word(pc + 9026) /\
           read (memory :> bytes128 (word_add stackpointer (word 6728))) s =
           p521_c4_xsel t 0 ctlw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 6728))] ,,
       MAYCHANGE [events])`;;
let c4_xsel256_1_goal = `!pc stackpointer tab t ctlw.
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6744),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 9026) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,33792)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb256lo 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb256lo 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb256lo 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb256lo 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb256lo 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb256lo 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb256lo 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb256lo 7) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6216))) s = usimd16 (p521_c4_cb256hi 0) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6248))) s = usimd16 (p521_c4_cb256hi 1) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6280))) s = usimd16 (p521_c4_cb256hi 2) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6312))) s = usimd16 (p521_c4_cb256hi 3) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6344))) s = usimd16 (p521_c4_cb256hi 4) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6376))) s = usimd16 (p521_c4_cb256hi 5) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6408))) s = usimd16 (p521_c4_cb256hi 6) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6440))) s = usimd16 (p521_c4_cb256hi 7) ctlw)
      (\s. read RIP s = word(pc + 9351) /\
           read (memory :> bytes128 (word_add stackpointer (word 6744))) s =
           p521_c4_xsel t 256 ctlw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 6744))] ,,
       MAYCHANGE [events])`;;
let c4_xsel256_2_goal = `!pc stackpointer tab t ctlw negw.
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6856),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 9351) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,33792)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb256lo 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb256lo 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb256lo 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb256lo 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb256lo 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb256lo 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb256lo 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb256lo 7) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6216))) s = usimd16 (p521_c4_cb256hi 0) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6248))) s = usimd16 (p521_c4_cb256hi 1) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6280))) s = usimd16 (p521_c4_cb256hi 2) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6312))) s = usimd16 (p521_c4_cb256hi 3) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6344))) s = usimd16 (p521_c4_cb256hi 4) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6376))) s = usimd16 (p521_c4_cb256hi 5) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6408))) s = usimd16 (p521_c4_cb256hi 6) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6440))) s = usimd16 (p521_c4_cb256hi 7) ctlw /\
           read YMM4 s = word_zx negw)
      (\s. read RIP s = word(pc + 9680) /\
           read (memory :> bytes128 (word_add stackpointer (word 6856))) s =
           word_xor (p521_c4_xsel t 512 ctlw) negw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 6856))] ,,
       MAYCHANGE [events])`;;
let c4_xsel256_3_goal = `!pc stackpointer tab t ctlw m5.
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6872),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 9680) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,33792)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb256lo 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb256lo 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb256lo 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb256lo 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb256lo 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb256lo 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb256lo 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb256lo 7) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6216))) s = usimd16 (p521_c4_cb256hi 0) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6248))) s = usimd16 (p521_c4_cb256hi 1) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6280))) s = usimd16 (p521_c4_cb256hi 2) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6312))) s = usimd16 (p521_c4_cb256hi 3) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6344))) s = usimd16 (p521_c4_cb256hi 4) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6376))) s = usimd16 (p521_c4_cb256hi 5) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6408))) s = usimd16 (p521_c4_cb256hi 6) ctlw /\
           read (memory :> bytes128 (word_add stackpointer (word 6440))) s = usimd16 (p521_c4_cb256hi 7) ctlw /\
           read YMM5 s = word_zx m5)
      (\s. read RIP s = word(pc + 10009) /\
           read (memory :> bytes128 (word_add stackpointer (word 6872))) s =
           word_xor (p521_c4_xsel t 768 ctlw) m5)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 6872))] ,,
       MAYCHANGE [events])`;;
let c4_xsel_ninstr = [(128,0),26; (128,1),26; (128,2),27; (128,3),27; (256,0),50; (256,1),50; (256,2),51; (256,3),51];;
let c4_row128_goal = `!pc stackpointer tab t ro dst ctlw negw.
     (!c. c < 16 ==> val(word_subword ctlw (8 * c,8):byte) < 128) /\
     ro + 256 <= 16896 /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (dst,32)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 7116) /\
           read RSP s = stackpointer /\ read RSI s = word_add tab (word ro) /\
           read R9 s = dst /\
           read (memory :> bytes(tab,16896)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb128 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb128 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb128 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb128 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb128 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb128 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb128 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb128 7) ctlw /\
           read YMM6 s = word_join negw (word 0:int128))
      (\s. read RIP s = word(pc + 7252) /\
           read (memory :> bytes256 dst) s = p521_c4_ysel t ro ctlw negw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes256 dst] ,,
       MAYCHANGE [events])`;;
let c4_row256_goal = `!pc stackpointer tab t ro dst ctlw negw.
     ro + 512 <= 33792 /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (dst,32)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 11405) /\
           read RSP s = stackpointer /\ read RSI s = word_add tab (word ro) /\
           read R9 s = dst /\
           read (memory :> bytes(tab,33792)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb256lo 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb256lo 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb256lo 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb256lo 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb256lo 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb256lo 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb256lo 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb256lo 7) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6216))) s = p521_c4_cv (p521_c4_cb256hi 0) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6248))) s = p521_c4_cv (p521_c4_cb256hi 1) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6280))) s = p521_c4_cv (p521_c4_cb256hi 2) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6312))) s = p521_c4_cv (p521_c4_cb256hi 3) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6344))) s = p521_c4_cv (p521_c4_cb256hi 4) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6376))) s = p521_c4_cv (p521_c4_cb256hi 5) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6408))) s = p521_c4_cv (p521_c4_cb256hi 6) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6440))) s = p521_c4_cv (p521_c4_cb256hi 7) ctlw /\
           read YMM6 s = word_join negw (word 0:int128))
      (\s. read RIP s = word(pc + 11717) /\
           read (memory :> bytes256 dst) s = p521_c4_ysel t ro ctlw negw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes256 dst] ,,
       MAYCHANGE [events])`;;
let c4_row_ninstr = [128,27; 256,51];;
let c4_xtr128_goal = `!pc stackpointer out cst (R:num->int128).
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6728),256) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (out,3456) /\
     nonoverlapping (word_add stackpointer (word 6728),256) (out,3456) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6728),256)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 6200) /\
           read RSP s = stackpointer /\ read RDI s = out /\ read RAX s = cst /\
           read (memory :> bytes128 (word_add stackpointer (word 6728))) s = R 0 /\
           read (memory :> bytes128 (word_add stackpointer (word 6744))) s = R 1 /\
           read (memory :> bytes128 (word_add stackpointer (word 6760))) s = R 2 /\
           read (memory :> bytes128 (word_add stackpointer (word 6776))) s = R 3 /\
           read (memory :> bytes128 (word_add stackpointer (word 6792))) s = R 4 /\
           read (memory :> bytes128 (word_add stackpointer (word 6808))) s = R 5 /\
           read (memory :> bytes128 (word_add stackpointer (word 6824))) s = R 6 /\
           read (memory :> bytes128 (word_add stackpointer (word 6840))) s = R 7 /\
           read (memory :> bytes128 (word_add stackpointer (word 6856))) s = R 8 /\
           read (memory :> bytes128 (word_add stackpointer (word 6872))) s = R 9 /\
           read (memory :> bytes128 (word_add stackpointer (word 6888))) s = R 10 /\
           read (memory :> bytes128 (word_add stackpointer (word 6904))) s = R 11 /\
           read (memory :> bytes128 (word_add stackpointer (word 6920))) s = R 12 /\
           read (memory :> bytes128 (word_add stackpointer (word 6936))) s = R 13 /\
           read (memory :> bytes128 (word_add stackpointer (word 6952))) s = R 14 /\
           read (memory :> bytes128 (word_add stackpointer (word 6968))) s = R 15 /\
           read (memory :> bytes128 (word_add cst (word 384))) s = word 19995677421114242069683571893740241920)
      (\s. read RIP s = word(pc + 7093) /\
           read (memory :> bytes128 (word_add out (word 64))) s = p521_c4_tcol R 0 /\
           read (memory :> bytes128 (word_add out (word 128))) s = p521_c4_tcol R 0 /\
           read (memory :> bytes128 (word_add out (word 496))) s = p521_c4_tcol R 1 /\
           read (memory :> bytes128 (word_add out (word 560))) s = p521_c4_tcol R 1 /\
           read (memory :> bytes128 (word_add out (word 928))) s = p521_c4_tcol R 2 /\
           read (memory :> bytes128 (word_add out (word 992))) s = p521_c4_tcol R 2 /\
           read (memory :> bytes128 (word_add out (word 1360))) s = p521_c4_tcol R 3 /\
           read (memory :> bytes128 (word_add out (word 1424))) s = p521_c4_tcol R 3 /\
           read (memory :> bytes128 (word_add out (word 1792))) s = p521_c4_tcol R 4 /\
           read (memory :> bytes128 (word_add out (word 1856))) s = p521_c4_tcol R 4 /\
           read (memory :> bytes128 (word_add out (word 2224))) s = p521_c4_tcol R 5 /\
           read (memory :> bytes128 (word_add out (word 2288))) s = p521_c4_tcol R 5 /\
           read (memory :> bytes128 (word_add out (word 2656))) s = p521_c4_tcol R 6 /\
           read (memory :> bytes128 (word_add out (word 2720))) s = p521_c4_tcol R 6 /\
           read (memory :> bytes128 (word_add out (word 3088))) s = p521_c4_tcol R 7 /\
           read (memory :> bytes128 (word_add out (word 3152))) s = p521_c4_tcol R 7)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6728),256)] ,,
       MAYCHANGE [memory :> bytes128 (word_add out (word 64));
                  memory :> bytes128 (word_add out (word 128));
                  memory :> bytes128 (word_add out (word 496));
                  memory :> bytes128 (word_add out (word 560));
                  memory :> bytes128 (word_add out (word 928));
                  memory :> bytes128 (word_add out (word 992));
                  memory :> bytes128 (word_add out (word 1360));
                  memory :> bytes128 (word_add out (word 1424));
                  memory :> bytes128 (word_add out (word 1792));
                  memory :> bytes128 (word_add out (word 1856));
                  memory :> bytes128 (word_add out (word 2224));
                  memory :> bytes128 (word_add out (word 2288));
                  memory :> bytes128 (word_add out (word 2656));
                  memory :> bytes128 (word_add out (word 2720));
                  memory :> bytes128 (word_add out (word 3088));
                  memory :> bytes128 (word_add out (word 3152))] ,,
       MAYCHANGE [events])`;;
let c4_xtr256_goal = `!pc stackpointer out cst (R:num->int128).
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6728),256) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (out,2304) /\
     nonoverlapping (word_add stackpointer (word 6728),256) (out,2304) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6728),256)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 10009) /\
           read RSP s = stackpointer /\ read RDI s = out /\ read RAX s = cst /\
           read (memory :> bytes128 (word_add stackpointer (word 6728))) s = R 0 /\
           read (memory :> bytes128 (word_add stackpointer (word 6744))) s = R 1 /\
           read (memory :> bytes128 (word_add stackpointer (word 6760))) s = R 2 /\
           read (memory :> bytes128 (word_add stackpointer (word 6776))) s = R 3 /\
           read (memory :> bytes128 (word_add stackpointer (word 6792))) s = R 4 /\
           read (memory :> bytes128 (word_add stackpointer (word 6808))) s = R 5 /\
           read (memory :> bytes128 (word_add stackpointer (word 6824))) s = R 6 /\
           read (memory :> bytes128 (word_add stackpointer (word 6840))) s = R 7 /\
           read (memory :> bytes128 (word_add stackpointer (word 6856))) s = R 8 /\
           read (memory :> bytes128 (word_add stackpointer (word 6872))) s = R 9 /\
           read (memory :> bytes128 (word_add stackpointer (word 6888))) s = R 10 /\
           read (memory :> bytes128 (word_add stackpointer (word 6904))) s = R 11 /\
           read (memory :> bytes128 (word_add stackpointer (word 6920))) s = R 12 /\
           read (memory :> bytes128 (word_add stackpointer (word 6936))) s = R 13 /\
           read (memory :> bytes128 (word_add stackpointer (word 6952))) s = R 14 /\
           read (memory :> bytes128 (word_add stackpointer (word 6968))) s = R 15 /\
           read (memory :> bytes128 (word_add cst (word 384))) s = word 19995677421114242069683571893740241920)
      (\s. read RIP s = word(pc + 11382) /\
           read (memory :> bytes128 (word_add out (word 64))) s = p521_c4_tcol R 0 /\
           read (memory :> bytes128 (word_add out (word 128))) s = p521_c4_tcol R 0 /\
           read (memory :> bytes128 (word_add out (word 208))) s = p521_c4_tcol R 1 /\
           read (memory :> bytes128 (word_add out (word 272))) s = p521_c4_tcol R 1 /\
           read (memory :> bytes128 (word_add out (word 352))) s = p521_c4_tcol R 2 /\
           read (memory :> bytes128 (word_add out (word 416))) s = p521_c4_tcol R 2 /\
           read (memory :> bytes128 (word_add out (word 496))) s = p521_c4_tcol R 3 /\
           read (memory :> bytes128 (word_add out (word 560))) s = p521_c4_tcol R 3 /\
           read (memory :> bytes128 (word_add out (word 640))) s = p521_c4_tcol R 4 /\
           read (memory :> bytes128 (word_add out (word 704))) s = p521_c4_tcol R 4 /\
           read (memory :> bytes128 (word_add out (word 784))) s = p521_c4_tcol R 5 /\
           read (memory :> bytes128 (word_add out (word 848))) s = p521_c4_tcol R 5 /\
           read (memory :> bytes128 (word_add out (word 928))) s = p521_c4_tcol R 6 /\
           read (memory :> bytes128 (word_add out (word 992))) s = p521_c4_tcol R 6 /\
           read (memory :> bytes128 (word_add out (word 1072))) s = p521_c4_tcol R 7 /\
           read (memory :> bytes128 (word_add out (word 1136))) s = p521_c4_tcol R 7 /\
           read (memory :> bytes128 (word_add out (word 1216))) s = p521_c4_tcol R 8 /\
           read (memory :> bytes128 (word_add out (word 1280))) s = p521_c4_tcol R 8 /\
           read (memory :> bytes128 (word_add out (word 1360))) s = p521_c4_tcol R 9 /\
           read (memory :> bytes128 (word_add out (word 1424))) s = p521_c4_tcol R 9 /\
           read (memory :> bytes128 (word_add out (word 1504))) s = p521_c4_tcol R 10 /\
           read (memory :> bytes128 (word_add out (word 1568))) s = p521_c4_tcol R 10 /\
           read (memory :> bytes128 (word_add out (word 1648))) s = p521_c4_tcol R 11 /\
           read (memory :> bytes128 (word_add out (word 1712))) s = p521_c4_tcol R 11 /\
           read (memory :> bytes128 (word_add out (word 1792))) s = p521_c4_tcol R 12 /\
           read (memory :> bytes128 (word_add out (word 1856))) s = p521_c4_tcol R 12 /\
           read (memory :> bytes128 (word_add out (word 1936))) s = p521_c4_tcol R 13 /\
           read (memory :> bytes128 (word_add out (word 2000))) s = p521_c4_tcol R 13 /\
           read (memory :> bytes128 (word_add out (word 2080))) s = p521_c4_tcol R 14 /\
           read (memory :> bytes128 (word_add out (word 2144))) s = p521_c4_tcol R 14 /\
           read (memory :> bytes128 (word_add out (word 2224))) s = p521_c4_tcol R 15 /\
           read (memory :> bytes128 (word_add out (word 2288))) s = p521_c4_tcol R 15)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6728),256)] ,,
       MAYCHANGE [memory :> bytes128 (word_add out (word 64));
                  memory :> bytes128 (word_add out (word 128));
                  memory :> bytes128 (word_add out (word 208));
                  memory :> bytes128 (word_add out (word 272));
                  memory :> bytes128 (word_add out (word 352));
                  memory :> bytes128 (word_add out (word 416));
                  memory :> bytes128 (word_add out (word 496));
                  memory :> bytes128 (word_add out (word 560));
                  memory :> bytes128 (word_add out (word 640));
                  memory :> bytes128 (word_add out (word 704));
                  memory :> bytes128 (word_add out (word 784));
                  memory :> bytes128 (word_add out (word 848));
                  memory :> bytes128 (word_add out (word 928));
                  memory :> bytes128 (word_add out (word 992));
                  memory :> bytes128 (word_add out (word 1072));
                  memory :> bytes128 (word_add out (word 1136));
                  memory :> bytes128 (word_add out (word 1216));
                  memory :> bytes128 (word_add out (word 1280));
                  memory :> bytes128 (word_add out (word 1360));
                  memory :> bytes128 (word_add out (word 1424));
                  memory :> bytes128 (word_add out (word 1504));
                  memory :> bytes128 (word_add out (word 1568));
                  memory :> bytes128 (word_add out (word 1648));
                  memory :> bytes128 (word_add out (word 1712));
                  memory :> bytes128 (word_add out (word 1792));
                  memory :> bytes128 (word_add out (word 1856));
                  memory :> bytes128 (word_add out (word 1936));
                  memory :> bytes128 (word_add out (word 2000));
                  memory :> bytes128 (word_add out (word 2080));
                  memory :> bytes128 (word_add out (word 2144));
                  memory :> bytes128 (word_add out (word 2224));
                  memory :> bytes128 (word_add out (word 2288))] ,,
       MAYCHANGE [events])`;;
let c4_ytr128_goal = `!pc stackpointer out cst (R:num->int256).
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6728),512) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (out,3112) /\
     nonoverlapping (word_add stackpointer (word 6728),512) (out,3112) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6728),512)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 7272) /\
           read RSP s = stackpointer /\ read RDI s = out /\
           read RAX s = cst /\
           read (memory :> bytes256 (word_add stackpointer (word 6728))) s = R 0 /\
           read (memory :> bytes256 (word_add stackpointer (word 6760))) s = R 1 /\
           read (memory :> bytes256 (word_add stackpointer (word 6792))) s = R 2 /\
           read (memory :> bytes256 (word_add stackpointer (word 6824))) s = R 3 /\
           read (memory :> bytes256 (word_add stackpointer (word 6856))) s = R 4 /\
           read (memory :> bytes256 (word_add stackpointer (word 6888))) s = R 5 /\
           read (memory :> bytes256 (word_add stackpointer (word 6920))) s = R 6 /\
           read (memory :> bytes256 (word_add stackpointer (word 6952))) s = R 7 /\
           read (memory :> bytes256 (word_add stackpointer (word 6984))) s = R 8 /\
           read (memory :> bytes256 (word_add stackpointer (word 7016))) s = R 9 /\
           read (memory :> bytes256 (word_add stackpointer (word 7048))) s = R 10 /\
           read (memory :> bytes256 (word_add stackpointer (word 7080))) s = R 11 /\
           read (memory :> bytes256 (word_add stackpointer (word 7112))) s = R 12 /\
           read (memory :> bytes256 (word_add stackpointer (word 7144))) s = R 13 /\
           read (memory :> bytes256 (word_add stackpointer (word 7176))) s = R 14 /\
           read (memory :> bytes256 (word_add stackpointer (word 7208))) s = R 15 /\
           read (memory :> bytes256 (word_add cst (word 384))) s = word 6804176441044321087878905729738441004249226682168521118260424147944895677440)
      (\s. read RIP s = word(pc + 8177) /\
           read (memory :> bytes128 out) s = p521_c4_tcol R 0 /\
           read (memory :> bytes128 (word_add out (word 72))) s = p521_c4_tcol R 16 /\
           read (memory :> bytes128 (word_add out (word 432))) s = p521_c4_tcol R 1 /\
           read (memory :> bytes128 (word_add out (word 504))) s = p521_c4_tcol R 17 /\
           read (memory :> bytes128 (word_add out (word 864))) s = p521_c4_tcol R 2 /\
           read (memory :> bytes128 (word_add out (word 936))) s = p521_c4_tcol R 18 /\
           read (memory :> bytes128 (word_add out (word 1296))) s = p521_c4_tcol R 3 /\
           read (memory :> bytes128 (word_add out (word 1368))) s = p521_c4_tcol R 19 /\
           read (memory :> bytes128 (word_add out (word 1728))) s = p521_c4_tcol R 4 /\
           read (memory :> bytes128 (word_add out (word 1800))) s = p521_c4_tcol R 20 /\
           read (memory :> bytes128 (word_add out (word 2160))) s = p521_c4_tcol R 5 /\
           read (memory :> bytes128 (word_add out (word 2232))) s = p521_c4_tcol R 21 /\
           read (memory :> bytes128 (word_add out (word 2592))) s = p521_c4_tcol R 6 /\
           read (memory :> bytes128 (word_add out (word 2664))) s = p521_c4_tcol R 22 /\
           read (memory :> bytes128 (word_add out (word 3024))) s = p521_c4_tcol R 7 /\
           read (memory :> bytes128 (word_add out (word 3096))) s = p521_c4_tcol R 23)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6728),512)] ,,
       MAYCHANGE [memory :> bytes128 out;
                  memory :> bytes128 (word_add out (word 72));
                  memory :> bytes128 (word_add out (word 432));
                  memory :> bytes128 (word_add out (word 504));
                  memory :> bytes128 (word_add out (word 864));
                  memory :> bytes128 (word_add out (word 936));
                  memory :> bytes128 (word_add out (word 1296));
                  memory :> bytes128 (word_add out (word 1368));
                  memory :> bytes128 (word_add out (word 1728));
                  memory :> bytes128 (word_add out (word 1800));
                  memory :> bytes128 (word_add out (word 2160));
                  memory :> bytes128 (word_add out (word 2232));
                  memory :> bytes128 (word_add out (word 2592));
                  memory :> bytes128 (word_add out (word 2664));
                  memory :> bytes128 (word_add out (word 3024));
                  memory :> bytes128 (word_add out (word 3096))] ,,
       MAYCHANGE [events])`;;
let c4_ytr256_goal = `!pc stackpointer out cst (R:num->int256).
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6728),512) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (out,2248) /\
     nonoverlapping (word_add stackpointer (word 6728),512) (out,2248) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6728),512)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 11737) /\
           read RSP s = stackpointer /\ read RDI s = out /\
           read RAX s = cst /\
           read (memory :> bytes256 (word_add stackpointer (word 6728))) s = R 0 /\
           read (memory :> bytes256 (word_add stackpointer (word 6760))) s = R 1 /\
           read (memory :> bytes256 (word_add stackpointer (word 6792))) s = R 2 /\
           read (memory :> bytes256 (word_add stackpointer (word 6824))) s = R 3 /\
           read (memory :> bytes256 (word_add stackpointer (word 6856))) s = R 4 /\
           read (memory :> bytes256 (word_add stackpointer (word 6888))) s = R 5 /\
           read (memory :> bytes256 (word_add stackpointer (word 6920))) s = R 6 /\
           read (memory :> bytes256 (word_add stackpointer (word 6952))) s = R 7 /\
           read (memory :> bytes256 (word_add stackpointer (word 6984))) s = R 8 /\
           read (memory :> bytes256 (word_add stackpointer (word 7016))) s = R 9 /\
           read (memory :> bytes256 (word_add stackpointer (word 7048))) s = R 10 /\
           read (memory :> bytes256 (word_add stackpointer (word 7080))) s = R 11 /\
           read (memory :> bytes256 (word_add stackpointer (word 7112))) s = R 12 /\
           read (memory :> bytes256 (word_add stackpointer (word 7144))) s = R 13 /\
           read (memory :> bytes256 (word_add stackpointer (word 7176))) s = R 14 /\
           read (memory :> bytes256 (word_add stackpointer (word 7208))) s = R 15 /\
           read (memory :> bytes256 (word_add cst (word 384))) s = word 6804176441044321087878905729738441004249226682168521118260424147944895677440)
      (\s. read RIP s = word(pc + 13138) /\
           read (memory :> bytes128 out) s = p521_c4_tcol R 0 /\
           read (memory :> bytes128 (word_add out (word 72))) s = p521_c4_tcol R 16 /\
           read (memory :> bytes128 (word_add out (word 144))) s = p521_c4_tcol R 1 /\
           read (memory :> bytes128 (word_add out (word 216))) s = p521_c4_tcol R 17 /\
           read (memory :> bytes128 (word_add out (word 288))) s = p521_c4_tcol R 2 /\
           read (memory :> bytes128 (word_add out (word 360))) s = p521_c4_tcol R 18 /\
           read (memory :> bytes128 (word_add out (word 432))) s = p521_c4_tcol R 3 /\
           read (memory :> bytes128 (word_add out (word 504))) s = p521_c4_tcol R 19 /\
           read (memory :> bytes128 (word_add out (word 576))) s = p521_c4_tcol R 4 /\
           read (memory :> bytes128 (word_add out (word 648))) s = p521_c4_tcol R 20 /\
           read (memory :> bytes128 (word_add out (word 720))) s = p521_c4_tcol R 5 /\
           read (memory :> bytes128 (word_add out (word 792))) s = p521_c4_tcol R 21 /\
           read (memory :> bytes128 (word_add out (word 864))) s = p521_c4_tcol R 6 /\
           read (memory :> bytes128 (word_add out (word 936))) s = p521_c4_tcol R 22 /\
           read (memory :> bytes128 (word_add out (word 1008))) s = p521_c4_tcol R 7 /\
           read (memory :> bytes128 (word_add out (word 1080))) s = p521_c4_tcol R 23 /\
           read (memory :> bytes128 (word_add out (word 1152))) s = p521_c4_tcol R 8 /\
           read (memory :> bytes128 (word_add out (word 1224))) s = p521_c4_tcol R 24 /\
           read (memory :> bytes128 (word_add out (word 1296))) s = p521_c4_tcol R 9 /\
           read (memory :> bytes128 (word_add out (word 1368))) s = p521_c4_tcol R 25 /\
           read (memory :> bytes128 (word_add out (word 1440))) s = p521_c4_tcol R 10 /\
           read (memory :> bytes128 (word_add out (word 1512))) s = p521_c4_tcol R 26 /\
           read (memory :> bytes128 (word_add out (word 1584))) s = p521_c4_tcol R 11 /\
           read (memory :> bytes128 (word_add out (word 1656))) s = p521_c4_tcol R 27 /\
           read (memory :> bytes128 (word_add out (word 1728))) s = p521_c4_tcol R 12 /\
           read (memory :> bytes128 (word_add out (word 1800))) s = p521_c4_tcol R 28 /\
           read (memory :> bytes128 (word_add out (word 1872))) s = p521_c4_tcol R 13 /\
           read (memory :> bytes128 (word_add out (word 1944))) s = p521_c4_tcol R 29 /\
           read (memory :> bytes128 (word_add out (word 2016))) s = p521_c4_tcol R 14 /\
           read (memory :> bytes128 (word_add out (word 2088))) s = p521_c4_tcol R 30 /\
           read (memory :> bytes128 (word_add out (word 2160))) s = p521_c4_tcol R 15 /\
           read (memory :> bytes128 (word_add out (word 2232))) s = p521_c4_tcol R 31)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6728),512)] ,,
       MAYCHANGE [memory :> bytes128 out;
                  memory :> bytes128 (word_add out (word 72));
                  memory :> bytes128 (word_add out (word 144));
                  memory :> bytes128 (word_add out (word 216));
                  memory :> bytes128 (word_add out (word 288));
                  memory :> bytes128 (word_add out (word 360));
                  memory :> bytes128 (word_add out (word 432));
                  memory :> bytes128 (word_add out (word 504));
                  memory :> bytes128 (word_add out (word 576));
                  memory :> bytes128 (word_add out (word 648));
                  memory :> bytes128 (word_add out (word 720));
                  memory :> bytes128 (word_add out (word 792));
                  memory :> bytes128 (word_add out (word 864));
                  memory :> bytes128 (word_add out (word 936));
                  memory :> bytes128 (word_add out (word 1008));
                  memory :> bytes128 (word_add out (word 1080));
                  memory :> bytes128 (word_add out (word 1152));
                  memory :> bytes128 (word_add out (word 1224));
                  memory :> bytes128 (word_add out (word 1296));
                  memory :> bytes128 (word_add out (word 1368));
                  memory :> bytes128 (word_add out (word 1440));
                  memory :> bytes128 (word_add out (word 1512));
                  memory :> bytes128 (word_add out (word 1584));
                  memory :> bytes128 (word_add out (word 1656));
                  memory :> bytes128 (word_add out (word 1728));
                  memory :> bytes128 (word_add out (word 1800));
                  memory :> bytes128 (word_add out (word 1872));
                  memory :> bytes128 (word_add out (word 1944));
                  memory :> bytes128 (word_add out (word 2016));
                  memory :> bytes128 (word_add out (word 2088));
                  memory :> bytes128 (word_add out (word 2160));
                  memory :> bytes128 (word_add out (word 2232))] ,,
       MAYCHANGE [events])`;;
let c4_block128_goal = `!pc stackpointer tab t ro0 ctlw negw out cst.
     (!c. c < 16 ==> val(word_subword ctlw (8 * c,8):byte) < 128) /\
     ro0 + 4096 <= 16896 /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6728),512) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (out,3112) /\
     nonoverlapping (word_add stackpointer (word 6728),512) (out,3112) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6728),512) /\
     nonoverlapping (tab,16896) (word_add stackpointer (word 6728),512)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 7103) /\
           read RSP s = stackpointer /\ read RSI s = word_add tab (word ro0) /\
           read RDI s = out /\ read RAX s = cst /\
           read (memory :> bytes(tab,16896)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb128 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb128 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb128 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb128 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb128 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb128 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb128 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb128 7) ctlw /\
           read YMM6 s = word_join negw (word 0:int128) /\
           read (memory :> bytes256 (word_add cst (word 384))) s = word 6804176441044321087878905729738441004249226682168521118260424147944895677440)
      (\s. read RIP s = word(pc + 8177) /\
           read RSI s = word_add tab (word (ro0 + 4096)) /\
           read (memory :> bytes128 out) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 0 /\
           read (memory :> bytes128 (word_add out (word 72))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 16 /\
           read (memory :> bytes128 (word_add out (word 432))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 1 /\
           read (memory :> bytes128 (word_add out (word 504))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 17 /\
           read (memory :> bytes128 (word_add out (word 864))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 2 /\
           read (memory :> bytes128 (word_add out (word 936))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 18 /\
           read (memory :> bytes128 (word_add out (word 1296))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 3 /\
           read (memory :> bytes128 (word_add out (word 1368))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 19 /\
           read (memory :> bytes128 (word_add out (word 1728))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 4 /\
           read (memory :> bytes128 (word_add out (word 1800))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 20 /\
           read (memory :> bytes128 (word_add out (word 2160))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 5 /\
           read (memory :> bytes128 (word_add out (word 2232))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 21 /\
           read (memory :> bytes128 (word_add out (word 2592))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 6 /\
           read (memory :> bytes128 (word_add out (word 2664))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 22 /\
           read (memory :> bytes128 (word_add out (word 3024))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 7 /\
           read (memory :> bytes128 (word_add out (word 3096))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 256 * i) ctlw negw) 23)
      (MAYCHANGE [RIP; RCX; RSI; R9] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6728),512)] ,,
       MAYCHANGE [memory :> bytes128 out;
                  memory :> bytes128 (word_add out (word 72));
                  memory :> bytes128 (word_add out (word 432));
                  memory :> bytes128 (word_add out (word 504));
                  memory :> bytes128 (word_add out (word 864));
                  memory :> bytes128 (word_add out (word 936));
                  memory :> bytes128 (word_add out (word 1296));
                  memory :> bytes128 (word_add out (word 1368));
                  memory :> bytes128 (word_add out (word 1728));
                  memory :> bytes128 (word_add out (word 1800));
                  memory :> bytes128 (word_add out (word 2160));
                  memory :> bytes128 (word_add out (word 2232));
                  memory :> bytes128 (word_add out (word 2592));
                  memory :> bytes128 (word_add out (word 2664));
                  memory :> bytes128 (word_add out (word 3024));
                  memory :> bytes128 (word_add out (word 3096))])`;;
let c4_block256_goal = `!pc stackpointer tab t ro0 ctlw negw out cst.
     ro0 + 8192 <= 33792 /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6728),512) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (out,2248) /\
     nonoverlapping (word_add stackpointer (word 6728),512) (out,2248) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6728),512) /\
     nonoverlapping (tab,33792) (word_add stackpointer (word 6728),512)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 11392) /\
           read RSP s = stackpointer /\ read RSI s = word_add tab (word ro0) /\
           read RDI s = out /\ read RAX s = cst /\
           read (memory :> bytes(tab,33792)) s = t /\
           read YMM8 s = p521_c4_cv (p521_c4_cb256lo 0) ctlw /\
           read YMM9 s = p521_c4_cv (p521_c4_cb256lo 1) ctlw /\
           read YMM10 s = p521_c4_cv (p521_c4_cb256lo 2) ctlw /\
           read YMM11 s = p521_c4_cv (p521_c4_cb256lo 3) ctlw /\
           read YMM12 s = p521_c4_cv (p521_c4_cb256lo 4) ctlw /\
           read YMM13 s = p521_c4_cv (p521_c4_cb256lo 5) ctlw /\
           read YMM14 s = p521_c4_cv (p521_c4_cb256lo 6) ctlw /\
           read YMM15 s = p521_c4_cv (p521_c4_cb256lo 7) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6216))) s = p521_c4_cv (p521_c4_cb256hi 0) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6248))) s = p521_c4_cv (p521_c4_cb256hi 1) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6280))) s = p521_c4_cv (p521_c4_cb256hi 2) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6312))) s = p521_c4_cv (p521_c4_cb256hi 3) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6344))) s = p521_c4_cv (p521_c4_cb256hi 4) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6376))) s = p521_c4_cv (p521_c4_cb256hi 5) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6408))) s = p521_c4_cv (p521_c4_cb256hi 6) ctlw /\
           read (memory :> bytes256 (word_add stackpointer (word 6440))) s = p521_c4_cv (p521_c4_cb256hi 7) ctlw /\
           read YMM6 s = word_join negw (word 0:int128) /\
           read (memory :> bytes256 (word_add cst (word 384))) s = word 6804176441044321087878905729738441004249226682168521118260424147944895677440)
      (\s. read RIP s = word(pc + 13138) /\
           read RSI s = word_add tab (word (ro0 + 8192)) /\
           read (memory :> bytes128 out) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 0 /\
           read (memory :> bytes128 (word_add out (word 72))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 16 /\
           read (memory :> bytes128 (word_add out (word 144))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 1 /\
           read (memory :> bytes128 (word_add out (word 216))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 17 /\
           read (memory :> bytes128 (word_add out (word 288))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 2 /\
           read (memory :> bytes128 (word_add out (word 360))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 18 /\
           read (memory :> bytes128 (word_add out (word 432))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 3 /\
           read (memory :> bytes128 (word_add out (word 504))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 19 /\
           read (memory :> bytes128 (word_add out (word 576))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 4 /\
           read (memory :> bytes128 (word_add out (word 648))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 20 /\
           read (memory :> bytes128 (word_add out (word 720))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 5 /\
           read (memory :> bytes128 (word_add out (word 792))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 21 /\
           read (memory :> bytes128 (word_add out (word 864))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 6 /\
           read (memory :> bytes128 (word_add out (word 936))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 22 /\
           read (memory :> bytes128 (word_add out (word 1008))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 7 /\
           read (memory :> bytes128 (word_add out (word 1080))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 23 /\
           read (memory :> bytes128 (word_add out (word 1152))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 8 /\
           read (memory :> bytes128 (word_add out (word 1224))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 24 /\
           read (memory :> bytes128 (word_add out (word 1296))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 9 /\
           read (memory :> bytes128 (word_add out (word 1368))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 25 /\
           read (memory :> bytes128 (word_add out (word 1440))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 10 /\
           read (memory :> bytes128 (word_add out (word 1512))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 26 /\
           read (memory :> bytes128 (word_add out (word 1584))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 11 /\
           read (memory :> bytes128 (word_add out (word 1656))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 27 /\
           read (memory :> bytes128 (word_add out (word 1728))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 12 /\
           read (memory :> bytes128 (word_add out (word 1800))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 28 /\
           read (memory :> bytes128 (word_add out (word 1872))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 13 /\
           read (memory :> bytes128 (word_add out (word 1944))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 29 /\
           read (memory :> bytes128 (word_add out (word 2016))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 14 /\
           read (memory :> bytes128 (word_add out (word 2088))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 30 /\
           read (memory :> bytes128 (word_add out (word 2160))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 15 /\
           read (memory :> bytes128 (word_add out (word 2232))) s = p521_c4_tcol (\i. p521_c4_ysel t (ro0 + 512 * i) ctlw negw) 31)
      (MAYCHANGE [RIP; RCX; RSI; R9] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6728),512)] ,,
       MAYCHANGE [memory :> bytes128 out;
                  memory :> bytes128 (word_add out (word 72));
                  memory :> bytes128 (word_add out (word 144));
                  memory :> bytes128 (word_add out (word 216));
                  memory :> bytes128 (word_add out (word 288));
                  memory :> bytes128 (word_add out (word 360));
                  memory :> bytes128 (word_add out (word 432));
                  memory :> bytes128 (word_add out (word 504));
                  memory :> bytes128 (word_add out (word 576));
                  memory :> bytes128 (word_add out (word 648));
                  memory :> bytes128 (word_add out (word 720));
                  memory :> bytes128 (word_add out (word 792));
                  memory :> bytes128 (word_add out (word 864));
                  memory :> bytes128 (word_add out (word 936));
                  memory :> bytes128 (word_add out (word 1008));
                  memory :> bytes128 (word_add out (word 1080));
                  memory :> bytes128 (word_add out (word 1152));
                  memory :> bytes128 (word_add out (word 1224));
                  memory :> bytes128 (word_add out (word 1296));
                  memory :> bytes128 (word_add out (word 1368));
                  memory :> bytes128 (word_add out (word 1440));
                  memory :> bytes128 (word_add out (word 1512));
                  memory :> bytes128 (word_add out (word 1584));
                  memory :> bytes128 (word_add out (word 1656));
                  memory :> bytes128 (word_add out (word 1728));
                  memory :> bytes128 (word_add out (word 1800));
                  memory :> bytes128 (word_add out (word 1872));
                  memory :> bytes128 (word_add out (word 1944));
                  memory :> bytes128 (word_add out (word 2016));
                  memory :> bytes128 (word_add out (word 2088));
                  memory :> bytes128 (word_add out (word 2160));
                  memory :> bytes128 (word_add out (word 2232))])`;;

let C4_CTL128 = time prove(c4_ctl128_goal, C4_CTL_TAC 128);;
let C4_CTL256 = time prove(c4_ctl256_goal, C4_CTL_TAC 256);;
let C4_XSEL128_0 = time prove(c4_xsel128_0_goal, C4_XSEL_TAC 128 0);;
let C4_XSEL128_1 = time prove(c4_xsel128_1_goal, C4_XSEL_TAC 128 1);;
let C4_XSEL128_2 = time prove(c4_xsel128_2_goal, C4_XSEL_TAC 128 2);;
let C4_XSEL128_3 = time prove(c4_xsel128_3_goal, C4_XSEL_TAC 128 3);;
let C4_XSEL256_0 = time prove(c4_xsel256_0_goal, C4_XSEL_TAC 256 0);;
let C4_XSEL256_1 = time prove(c4_xsel256_1_goal, C4_XSEL_TAC 256 1);;
let C4_XSEL256_2 = time prove(c4_xsel256_2_goal, C4_XSEL_TAC 256 2);;
let C4_XSEL256_3 = time prove(c4_xsel256_3_goal, C4_XSEL_TAC 256 3);;
let C4_ROW128 = time prove(c4_row128_goal, C4_ROW_TAC 128);;
let C4_ROW256 = time prove(c4_row256_goal, C4_ROW_TAC 256);;
let C4_XTR128 = time prove(c4_xtr128_goal, C4_XTR_TAC 128);;
let C4_XTR256 = time prove(c4_xtr256_goal, C4_XTR_TAC 256);;
let C4_YTR128 = time prove(c4_ytr128_goal, C4_XTR_TAC 128);;
let C4_YTR256 = time prove(c4_ytr256_goal, C4_XTR_TAC 256);;

(* Apply an ensures lemma th (specialized by insts) as one big step from the *)
(* current state; its hypotheses are discharged by hyptac.                  *)

let C4_LEMMA_STEP_TAC execth th insts hyptac (asl,w) =
  let n = c4_state_num (asl,w) in
  let sv = "s"^string_of_int(n+1) in
  let th' = REWRITE_RULE[fst execth; SOME_FLAGS] (ISPECL insts th) in
  (MP_TAC th' THEN
   (if is_imp(concl th') && is_imp(snd(strip_forall(concl th'))) &&
       not (is_comb(fst(dest_imp(concl th'))) &&
            name_of(fst(strip_comb(fst(dest_imp(concl th'))))) = "ensures")
    then ANTS_TAC THENL [hyptac; ALL_TAC] else ALL_TAC) THEN
   X86_BIGSTEP_TAC execth sv) (asl,w);;

let C4_HYP_TAC =
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE
   ASM_ARITH_TAC ORELSE
   NONOVERLAPPING_TAC);;

(* the value v of the fact `read c s = v` for the current state *)

let c4_read_val c (asl,w) =
  let n = c4_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let tm = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,c),sv) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = tm) asl)));;

let C4_ROW_STEP_TAC n (asl,w) =
  let rowth = if n = 128 then C4_ROW128 else C4_ROW256 in
  let rsi = c4_read_val `RSI` (asl,w) and r9 = c4_read_val `R9` (asl,w) in
  let ro = rand(rand rsi) in
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC rowth
   [`pc:num`; `stackpointer:int64`; `tab:int64`; `t:num`; ro; r9;
    `ctlw:int128`; `negw:int128`] C4_HYP_TAC (asl,w);;

(* normalize the address facts of RSI and R9 after the add steps *)

let C4_NORM_ADDR_TAC =
  let conv = ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC
             REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhand c) && is_comb(rator(lhand c)) &&
       (rand(rator(lhand c)) = `RSI` || rand(rator(lhand c)) = `R9`)
    then CONV_RULE conv th else th);;

let C4_BLOCK_TAC n =
  let ytrth = if n = 128 then C4_YTR128 else C4_YTR256 in
  let g = n / 16 in
  let rows = subst [mk_small_numeral (32 * g),`k:num`]
                `\i. p521_c4_ysel t (ro0 + k * i) ctlw negw` in
  REWRITE_TAC[fst P521_JSCALARMULBASE_ROUTINES_EXEC; SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (1--2) THEN
  MAP_EVERY (fun i ->
    C4_ROW_STEP_TAC n THEN
    W(fun (asl,w) -> let k = c4_state_num (asl,w) in
       X86_STEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC ((k+1)--(k+4))) THEN
    C4_NORM_ADDR_TAC) (0--15) THEN
  W(fun (asl,w) ->
    let ytr' = CONV_RULE(DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC
                         REWRITE_CONV[ADD_CLAUSES])
                (ISPECL [`pc:num`; `stackpointer:int64`; `out:int64`; `cst:int64`; rows] ytrth) in
    C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC ytr' [] C4_HYP_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES];;

let C4_BLOCK128 = time prove(c4_block128_goal, C4_BLOCK_TAC 128);;
let C4_BLOCK256 = time prove(c4_block256_goal, C4_BLOCK_TAC 256);;

let C4_VAL_BYTES128 = prove
 (`!a s. val(read (memory :> bytes128 a) s) = read (memory :> bytes(a,16)) s`,
  REWRITE_TAC[BYTES128_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  REWRITE_TAC[DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV);;

let C4_VAL_BYTES64 = prove
 (`!a s. val(read (memory :> bytes64 a) s) = read (memory :> bytes(a,8)) s`,
  REWRITE_TAC[BYTES64_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let C4_BYTES72 = prove
 (`!a s. bignum_from_memory (a,9) s =
         val(read (memory :> bytes128 a) s) +
         2 EXP 128 * val(read (memory :> bytes128 (word_add a (word 16))) s) +
         2 EXP 256 * val(read (memory :> bytes128 (word_add a (word 32))) s) +
         2 EXP 384 * val(read (memory :> bytes128 (word_add a (word 48))) s) +
         2 EXP 512 * val(read (memory :> bytes64 (word_add a (word 64))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C4_VAL_BYTES128; C4_VAL_BYTES64] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; READ_COMPONENT_COMPOSE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `72 = 16 + 56 /\ 56 = 16 + 40 /\ 40 = 16 + 24 /\ 24 = 16 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let C4_VAL5_CONG = prove
 (`!(a0:int128) (a1:int128) (a2:int128) (a3:int128) (a4:int64)
    (b0:int128) (b1:int128) (b2:int128) (b3:int128) (b4:int64).
     a0 = b0 /\ a1 = b1 /\ a2 = b2 /\ a3 = b3 /\ a4 = b4
     ==> val a0 + 2 EXP 128 * val a1 + 2 EXP 256 * val a2 + 2 EXP 384 * val a3 +
         2 EXP 512 * val a4 =
         val b0 + 2 EXP 128 * val b1 + 2 EXP 256 * val b2 + 2 EXP 384 * val b3 +
         2 EXP 512 * val b4`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let c4_pass128_goal = `!pc stackpointer returnaddress tab t ctlp ctlw negp negw out cst.
     (!c. c < 16 ==> val(word_subword ctlw (8 * c,8):byte) < 128) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6216),1024) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (out,3456) /\
     nonoverlapping (word_add stackpointer (word 6216),1024) (out,3456) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6216),1024) /\
     nonoverlapping (cst,416) (out,3456) /\
     nonoverlapping (tab,16896) (word_add stackpointer (word 6216),1024) /\
     nonoverlapping (tab,16896) (out,3456) /\
     nonoverlapping (stackpointer,8) (out,3456) /\
     nonoverlapping (ctlp,16) (word_add stackpointer (word 6216),1024) /\
     nonoverlapping (negp,16) (word_add stackpointer (word 6216),1024)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 5366) /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read RSI s = tab /\ read RDX s = ctlp /\ read RCX s = negp /\
           read RDI s = out /\ read RAX s = cst /\
           read (memory :> bytes(tab,16896)) s = t /\
           read (memory :> bytes128 ctlp) s = ctlw /\
           read (memory :> bytes128 negp) s = negw /\
           read (memory :> bytes(cst,416)) s = 39529584245446111788329233735434605192566308827661092699816780373217251415273174811759353150257756090577812509552986080338737872687250618126638617790613252081185833536710140248611032272947725841350033449599151649505583753666440950571237183226517325614193874738900338445621734704829153844651427809242343847764091908221143746476587802586571925323550563678411504614735218240810035713161313392486927063917572979459176830977600616490437100062007032950702419175553939985081244610465978731752733240349814207655493945973754800057504777186888519448136475647468892242702315710792787214676651775038644196565284055752844000270015408069427134163448005905659697072448117680925483923950227511449104674693697107641606529308221196457568663527548063441435661063607338626929374552130681748031035251085131487206940378439783359188954605705472940935281410438679644568765442309575586669228538246348479732202958120125424344072182521624673069821272115972968078067409093412708882204459394113899853005004810317973663567086354432)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           bignum_from_memory (out,9) s = p521_c4_lx t 128 (val(word_subword ctlw (0,8):byte)) /\
           bignum_from_memory (word_add out (word 72),9) s = p521_c4_ly t 128 (val(word_subword ctlw (0,8):byte)) (word_subword negw (0,8)) /\
           bignum_from_memory (word_add out (word 432),9) s = p521_c4_lx t 128 (val(word_subword ctlw (8,8):byte)) /\
           bignum_from_memory (word_add out (word 504),9) s = p521_c4_ly t 128 (val(word_subword ctlw (8,8):byte)) (word_subword negw (8,8)) /\
           bignum_from_memory (word_add out (word 864),9) s = p521_c4_lx t 128 (val(word_subword ctlw (16,8):byte)) /\
           bignum_from_memory (word_add out (word 936),9) s = p521_c4_ly t 128 (val(word_subword ctlw (16,8):byte)) (word_subword negw (16,8)) /\
           bignum_from_memory (word_add out (word 1296),9) s = p521_c4_lx t 128 (val(word_subword ctlw (24,8):byte)) /\
           bignum_from_memory (word_add out (word 1368),9) s = p521_c4_ly t 128 (val(word_subword ctlw (24,8):byte)) (word_subword negw (24,8)) /\
           bignum_from_memory (word_add out (word 1728),9) s = p521_c4_lx t 128 (val(word_subword ctlw (32,8):byte)) /\
           bignum_from_memory (word_add out (word 1800),9) s = p521_c4_ly t 128 (val(word_subword ctlw (32,8):byte)) (word_subword negw (32,8)) /\
           bignum_from_memory (word_add out (word 2160),9) s = p521_c4_lx t 128 (val(word_subword ctlw (40,8):byte)) /\
           bignum_from_memory (word_add out (word 2232),9) s = p521_c4_ly t 128 (val(word_subword ctlw (40,8):byte)) (word_subword negw (40,8)) /\
           bignum_from_memory (word_add out (word 2592),9) s = p521_c4_lx t 128 (val(word_subword ctlw (48,8):byte)) /\
           bignum_from_memory (word_add out (word 2664),9) s = p521_c4_ly t 128 (val(word_subword ctlw (48,8):byte)) (word_subword negw (48,8)) /\
           bignum_from_memory (word_add out (word 3024),9) s = p521_c4_lx t 128 (val(word_subword ctlw (56,8):byte)) /\
           bignum_from_memory (word_add out (word 3096),9) s = p521_c4_ly t 128 (val(word_subword ctlw (56,8):byte)) (word_subword negw (56,8)))
      (MAYCHANGE [RSP; RIP; RCX; RSI; RDI; R9; R11] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6216),1024)] ,,
       MAYCHANGE [memory :> bytes(out,144);
                  memory :> bytes(word_add out (word 432),144);
                  memory :> bytes(word_add out (word 864),144);
                  memory :> bytes(word_add out (word 1296),144);
                  memory :> bytes(word_add out (word 1728),144);
                  memory :> bytes(word_add out (word 2160),144);
                  memory :> bytes(word_add out (word 2592),144);
                  memory :> bytes(word_add out (word 3024),144)])`;;
let c4_pass256_goal = `!pc stackpointer returnaddress tab t ctlp ctlw negp negw out cst.
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_add stackpointer (word 6216),1024) /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (out,2304) /\
     nonoverlapping (word_add stackpointer (word 6216),1024) (out,2304) /\
     nonoverlapping (cst,416) (word_add stackpointer (word 6216),1024) /\
     nonoverlapping (cst,416) (out,2304) /\
     nonoverlapping (tab,33792) (word_add stackpointer (word 6216),1024) /\
     nonoverlapping (tab,33792) (out,2304) /\
     nonoverlapping (stackpointer,8) (out,2304) /\
     nonoverlapping (ctlp,16) (word_add stackpointer (word 6216),1024) /\
     nonoverlapping (negp,16) (word_add stackpointer (word 6216),1024)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 8196) /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read RSI s = tab /\ read RDX s = ctlp /\ read RCX s = negp /\
           read RDI s = out /\ read RAX s = cst /\
           read (memory :> bytes(tab,33792)) s = t /\
           read (memory :> bytes128 ctlp) s = ctlw /\
           read (memory :> bytes128 negp) s = negw /\
           read (memory :> bytes(cst,416)) s = 39529584245446111788329233735434605192566308827661092699816780373217251415273174811759353150257756090577812509552986080338737872687250618126638617790613252081185833536710140248611032272947725841350033449599151649505583753666440950571237183226517325614193874738900338445621734704829153844651427809242343847764091908221143746476587802586571925323550563678411504614735218240810035713161313392486927063917572979459176830977600616490437100062007032950702419175553939985081244610465978731752733240349814207655493945973754800057504777186888519448136475647468892242702315710792787214676651775038644196565284055752844000270015408069427134163448005905659697072448117680925483923950227511449104674693697107641606529308221196457568663527548063441435661063607338626929374552130681748031035251085131487206940378439783359188954605705472940935281410438679644568765442309575586669228538246348479732202958120125424344072182521624673069821272115972968078067409093412708882204459394113899853005004810317973663567086354432)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           bignum_from_memory (out,9) s = p521_c4_lx t 256 (val(word_subword ctlw (0,8):byte)) /\
           bignum_from_memory (word_add out (word 72),9) s = p521_c4_ly t 256 (val(word_subword ctlw (0,8):byte)) (word_subword negw (0,8)) /\
           bignum_from_memory (word_add out (word 144),9) s = p521_c4_lx t 256 (val(word_subword ctlw (8,8):byte)) /\
           bignum_from_memory (word_add out (word 216),9) s = p521_c4_ly t 256 (val(word_subword ctlw (8,8):byte)) (word_subword negw (8,8)) /\
           bignum_from_memory (word_add out (word 288),9) s = p521_c4_lx t 256 (val(word_subword ctlw (16,8):byte)) /\
           bignum_from_memory (word_add out (word 360),9) s = p521_c4_ly t 256 (val(word_subword ctlw (16,8):byte)) (word_subword negw (16,8)) /\
           bignum_from_memory (word_add out (word 432),9) s = p521_c4_lx t 256 (val(word_subword ctlw (24,8):byte)) /\
           bignum_from_memory (word_add out (word 504),9) s = p521_c4_ly t 256 (val(word_subword ctlw (24,8):byte)) (word_subword negw (24,8)) /\
           bignum_from_memory (word_add out (word 576),9) s = p521_c4_lx t 256 (val(word_subword ctlw (32,8):byte)) /\
           bignum_from_memory (word_add out (word 648),9) s = p521_c4_ly t 256 (val(word_subword ctlw (32,8):byte)) (word_subword negw (32,8)) /\
           bignum_from_memory (word_add out (word 720),9) s = p521_c4_lx t 256 (val(word_subword ctlw (40,8):byte)) /\
           bignum_from_memory (word_add out (word 792),9) s = p521_c4_ly t 256 (val(word_subword ctlw (40,8):byte)) (word_subword negw (40,8)) /\
           bignum_from_memory (word_add out (word 864),9) s = p521_c4_lx t 256 (val(word_subword ctlw (48,8):byte)) /\
           bignum_from_memory (word_add out (word 936),9) s = p521_c4_ly t 256 (val(word_subword ctlw (48,8):byte)) (word_subword negw (48,8)) /\
           bignum_from_memory (word_add out (word 1008),9) s = p521_c4_lx t 256 (val(word_subword ctlw (56,8):byte)) /\
           bignum_from_memory (word_add out (word 1080),9) s = p521_c4_ly t 256 (val(word_subword ctlw (56,8):byte)) (word_subword negw (56,8)) /\
           bignum_from_memory (word_add out (word 1152),9) s = p521_c4_lx t 256 (val(word_subword ctlw (64,8):byte)) /\
           bignum_from_memory (word_add out (word 1224),9) s = p521_c4_ly t 256 (val(word_subword ctlw (64,8):byte)) (word_subword negw (64,8)) /\
           bignum_from_memory (word_add out (word 1296),9) s = p521_c4_lx t 256 (val(word_subword ctlw (72,8):byte)) /\
           bignum_from_memory (word_add out (word 1368),9) s = p521_c4_ly t 256 (val(word_subword ctlw (72,8):byte)) (word_subword negw (72,8)) /\
           bignum_from_memory (word_add out (word 1440),9) s = p521_c4_lx t 256 (val(word_subword ctlw (80,8):byte)) /\
           bignum_from_memory (word_add out (word 1512),9) s = p521_c4_ly t 256 (val(word_subword ctlw (80,8):byte)) (word_subword negw (80,8)) /\
           bignum_from_memory (word_add out (word 1584),9) s = p521_c4_lx t 256 (val(word_subword ctlw (88,8):byte)) /\
           bignum_from_memory (word_add out (word 1656),9) s = p521_c4_ly t 256 (val(word_subword ctlw (88,8):byte)) (word_subword negw (88,8)) /\
           bignum_from_memory (word_add out (word 1728),9) s = p521_c4_lx t 256 (val(word_subword ctlw (96,8):byte)) /\
           bignum_from_memory (word_add out (word 1800),9) s = p521_c4_ly t 256 (val(word_subword ctlw (96,8):byte)) (word_subword negw (96,8)) /\
           bignum_from_memory (word_add out (word 1872),9) s = p521_c4_lx t 256 (val(word_subword ctlw (104,8):byte)) /\
           bignum_from_memory (word_add out (word 1944),9) s = p521_c4_ly t 256 (val(word_subword ctlw (104,8):byte)) (word_subword negw (104,8)) /\
           bignum_from_memory (word_add out (word 2016),9) s = p521_c4_lx t 256 (val(word_subword ctlw (112,8):byte)) /\
           bignum_from_memory (word_add out (word 2088),9) s = p521_c4_ly t 256 (val(word_subword ctlw (112,8):byte)) (word_subword negw (112,8)) /\
           bignum_from_memory (word_add out (word 2160),9) s = p521_c4_lx t 256 (val(word_subword ctlw (120,8):byte)) /\
           bignum_from_memory (word_add out (word 2232),9) s = p521_c4_ly t 256 (val(word_subword ctlw (120,8):byte)) (word_subword negw (120,8)))
      (MAYCHANGE [RSP; RIP; RCX; RSI; RDI; R9; R11] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6216),1024)] ,,
       MAYCHANGE [memory :> bytes(out,144);
                  memory :> bytes(word_add out (word 144),144);
                  memory :> bytes(word_add out (word 288),144);
                  memory :> bytes(word_add out (word 432),144);
                  memory :> bytes(word_add out (word 576),144);
                  memory :> bytes(word_add out (word 720),144);
                  memory :> bytes(word_add out (word 864),144);
                  memory :> bytes(word_add out (word 1008),144);
                  memory :> bytes(word_add out (word 1152),144);
                  memory :> bytes(word_add out (word 1296),144);
                  memory :> bytes(word_add out (word 1440),144);
                  memory :> bytes(word_add out (word 1584),144);
                  memory :> bytes(word_add out (word 1728),144);
                  memory :> bytes(word_add out (word 1872),144);
                  memory :> bytes(word_add out (word 2016),144);
                  memory :> bytes(word_add out (word 2160),144)])`;;

(* The constant facts of a pass from read (memory :> bytes(cst,416)) s0 *)

let C4_CONST_FACTS_TAC =
  let rd256,rd128 = CONJ_PAIR P521_C4_READ_CHUNK in
  let mk big k wth =
    let th0 = SPECL [`cst:int64`; `416`; rand(concl wth); `s0:x86state`; mk_small_numeral k]
                    (if big then rd256 else rd128) in
    let th1 = MP (CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 |> REWRITE_RULE[])
                 wth in
    let th2 = CONV_RULE(RAND_CONV(REWRITE_CONV[p521_c4_chunk] THENC
                 NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)) th1 in
    if k = 0 then REWRITE_RULE[WORD_ADD_0] th2 else th2 in
  FIRST_ASSUM(fun wth ->
    if can (term_match [] `read (memory :> bytes(cst,416)) s0 = c`) (concl wth) then
      MAP_EVERY (fun (big,k) -> ASSUME_TAC(mk big k wth))
        [true,0; true,32; true,64; true,96; true,128; true,160; true,192; true,224;
         true,256; true,288; true,320; false,352; false,384; true,384]
    else NO_TAC);;

let C4_INSERT0_JOIN = prove
 (`!x:int128. (word_insert (word 0:int256) (128,128) x:int256) =
              (word_join x (word 0:int128):int256)`,
  CONV_TAC WORD_BLAST);;

let C4_MASK_NORM_TAC =
  RULE_ASSUM_TAC(fun th ->
    if c4_is_vreg_fact (concl th) then
      CONV_RULE(RAND_CONV(REWRITE_CONV[C4_ZX_ZX_128; C4_INSERT0_JOIN])) th
    else th);;

let c4_m5 = `word_and negw (word 1334440654591915542993625911497130241:int128)`;;

let c4_xrows n m5 =
  let g = n / 16 in
  let v0 = subst [mk_small_numeral 0,`k:num`] `p521_c4_xsel t k ctlw`
  and v1 = subst [mk_small_numeral (16 * g),`k:num`] `p521_c4_xsel t k ctlw`
  and v8 = subst [mk_small_numeral (32 * g),`k:num`] `word_xor (p521_c4_xsel t k ctlw) negw`
  and v9 = subst [mk_small_numeral (48 * g),`k:num`; m5,`m:int128`]
             `word_xor (p521_c4_xsel t k ctlw) m` in
  subst [v0,`v0:int128`; v1,`v1:int128`; v8,`v8:int128`; v9,`v9:int128`]
   `\i. if i = 0 then v0 else if i = 1 then v1 else if i = 8 then v8
        else if i = 9 then v9 else word 0:int128`;;

let C4_XTR_STEP_TAC n m5 =
  let xtr = if n = 128 then C4_XTR128 else C4_XTR256 in
  let th = CONV_RULE(DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC
                     REWRITE_CONV[COND_CLAUSES])
            (ISPECL [`pc:num`; `stackpointer:int64`; `out:int64`; `cst:int64`;
                     c4_xrows n m5] xtr) in
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC th [] C4_HYP_TAC;;

let C4_SPLIT_LANES_TAC =
  let rule = GEN_REWRITE_RULE I [el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] in
  let conv = CONV_RULE (BINOP_CONV(LAND_CONV
               (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) in
  let is_lane tm =
    match tm with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
           Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const("bytes128",_),a))),_)),_)
        -> free_in `out:int64` a
    | _ -> false in
  EVERY_ASSUM (fun th ->
    if is_lane (concl th) then STRIP_ASSUME_TAC (conv (rule th)) else ALL_TAC);;

let C4_BLOCK_STEP_TAC n k (asl,w) =
  let blk = if n = 128 then C4_BLOCK128 else C4_BLOCK256 in
  let g = n / 16 in
  let ro0 = mk_small_numeral (64 * g + 512 * g * k) in
  let rdi = c4_read_val `RDI` (asl,w) in
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC blk
   [`pc:num`; `stackpointer:int64`; `tab:int64`; `t:num`; ro0; `ctlw:int128`;
    `negw:int128`; rdi; `cst:int64`] C4_HYP_TAC (asl,w);;

let C4_NORM_RDI_TAC =
  let conv = ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC
             REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhand c) && is_comb(rator(lhand c)) &&
       rand(rator(lhand c)) = `RDI`
    then CONV_RULE conv th else th);;

let C4_NORM_MEM_ADDR_TAC =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhand c) &&
       (match lhand c with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
        | _ -> false)
    then CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) th
    else th);;

let C4_BYTE_NORM2_CONV =
  let rwc = GEN_REWRITE_CONV I ([WORD_SUBWORD_OR; WORD_SUBWORD_XOR; WORD_SUBWORD_AND;
                                 COND_CLAUSES; C4_ZX_ZX_128; C4_ZX_ZX_256;
                                 WORD_ZX_TRIVIAL] @
                                P521_C4_CV_BYTES @ P521_C4_USIMD16_BYTES) in
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC rwc ORELSEC BETA_CONV ORELSEC
                  WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let P521_C4_WORD_EQ_BYTES64 = prove
 (`!x y:int64.
     (word_subword x (0,8):byte) = word_subword y (0,8) /\
     (word_subword x (8,8):byte) = word_subword y (8,8) /\
     (word_subword x (16,8):byte) = word_subword y (16,8) /\
     (word_subword x (24,8):byte) = word_subword y (24,8) /\
     (word_subword x (32,8):byte) = word_subword y (32,8) /\
     (word_subword x (40,8):byte) = word_subword y (40,8) /\
     (word_subword x (48,8):byte) = word_subword y (48,8) /\
     (word_subword x (56,8):byte) = word_subword y (56,8)
     ==> x = y`,
  CONV_TAC WORD_BLAST);;

let C4_LANE_WORD_TAC =
  W(fun (asl,w) ->
    let ty = type_of(lhs w) in
    let th = if ty = `:int128` then P521_C4_WORD_EQ_BYTES128
             else P521_C4_WORD_EQ_BYTES64 in
    MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    CONV_TAC(BINOP_CONV C4_BYTE_NORM2_CONV) THEN
    REWRITE_TAC[ADD_ASSOC; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV);;

let C4_LANE_TAC =
  REWRITE_TAC[C4_BYTES72] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p521_c4_lx; p521_c4_ly] THEN MATCH_MP_TAC C4_VAL5_CONG THEN
  REWRITE_TAC[p521_c4_tcol; p521_c4_ysel; p521_c4_xblk; p521_c4_yblk;
              p521_c4_xw8; p521_c4_yw8; p521_c4_xsel] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN C4_LANE_WORD_TAC;;

let P521_C4_CV_LO = prove
 (`!f c. word_subword (p521_c4_cv f c) (0,128):int128 = usimd16 f c`,
  REWRITE_TAC[p521_c4_cv] THEN CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[]);;

let C4_CTLV_SPLIT_TAC =
  let rule = GEN_REWRITE_RULE I [el 0 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] in
  let is_ctlv tm =
    match tm with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
           Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const("bytes256",_),_))),_)),v)
        -> (match v with Comb(Comb(Const("p521_c4_cv",_),_),_) -> true | _ -> false)
    | _ -> false in
  EVERY_ASSUM (fun th ->
    if is_ctlv (concl th) then
      ASSUME_TAC(REWRITE_RULE[P521_C4_CV_LO] (CONJUNCT1(rule th)))
    else ALL_TAC);;

let C4_PASS_TAC n =
  let ctl = if n = 128 then C4_CTL128 else C4_CTL256 in
  let xs = if n = 128 then [C4_XSEL128_0; C4_XSEL128_1; C4_XSEL128_2; C4_XSEL128_3]
           else [C4_XSEL256_0; C4_XSEL256_1; C4_XSEL256_2; C4_XSEL256_3] in
  let base = [`pc:num`; `stackpointer:int64`; `tab:int64`; `t:num`; `ctlw:int128`] in
  REWRITE_TAC[fst P521_JSCALARMULBASE_ROUTINES_EXEC; SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN C4_CONST_FACTS_TAC THEN
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC ctl
   [`pc:num`; `stackpointer:int64`; `ctlp:int64`; `ctlw:int128`; `cst:int64`] C4_HYP_TAC THEN
  (if n = 256 then C4_CTLV_SPLIT_TAC else ALL_TAC) THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (2--5) THEN C4_MASK_NORM_TAC THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (6--17) THEN
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (el 0 xs) base C4_HYP_TAC THEN
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (el 1 xs) base C4_HYP_TAC THEN
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (el 2 xs) (base @ [`negw:int128`]) C4_HYP_TAC THEN
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (el 3 xs) (base @ [c4_m5]) C4_HYP_TAC THEN
  C4_XTR_STEP_TAC n c4_m5 THEN
  C4_SPLIT_LANES_TAC THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC (23--24) THEN C4_NORM_ADDR_TAC THEN
  MAP_EVERY (fun k ->
    C4_BLOCK_STEP_TAC n k THEN
    W(fun (asl,w) -> let j = c4_state_num (asl,w) in
       X86_STEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC ((j+1)--(j+4))) THEN
    C4_NORM_RDI_TAC THEN C4_NORM_ADDR_TAC) (0--3) THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC [45] THEN
  ENSURES_FINAL_STATE_TAC THEN C4_NORM_MEM_ADDR_TAC THEN
  REPEAT CONJ_TAC THEN (ASM_REWRITE_TAC[] THEN NO_TAC ORELSE C4_LANE_TAC);;

let C4_PASS128 = time prove(c4_pass128_goal, C4_PASS_TAC 128);;
let C4_PASS256 = time prove(c4_pass256_goal, C4_PASS_TAC 256);;

(* ------------------------------------------------------------------------- *)
(* The column routines: their let-chains from the facts of the               *)
(* calls (P521_COMB_LET_MATCH).                                              *)
(* ------------------------------------------------------------------------- *)

let c4_start_goal = `!cur nxt cur3 nxt3 x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3 pc stackpointer returnaddress.
     x0 < p_521 /\
     y0 < p_521 /\
     x1 < p_521 /\
     y1 < p_521 /\
     x2 < p_521 /\
     y2 < p_521 /\
     x3 < p_521 /\
     y3 < p_521 /\
     nx0 < p_521 /\
     nx1 < p_521 /\
     nx2 < p_521 /\
     nx3 < p_521 /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_sub stackpointer (word 120),7728) /\
     nonoverlapping (cur,432) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (cur,432) (word_add stackpointer (word 6216),1384) /\
     nonoverlapping (nxt,432) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (nxt,432) (word_add stackpointer (word 6216),1384) /\
     nonoverlapping (cur3,144) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (cur3,144) (word_add stackpointer (word 6216),1384) /\
     nonoverlapping (nxt3,144) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (nxt3,144) (word_add stackpointer (word 6216),1384)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word pc /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read RBP s = cur /\
           read R12 s = nxt /\
           read R13 s = cur3 /\
           read R14 s = nxt3 /\
           bignum_from_memory (cur,9) s = x0 /\
           bignum_from_memory (word_add cur (word 72),9) s = y0 /\
           bignum_from_memory (word_add cur (word 144),9) s = x1 /\
           bignum_from_memory (word_add cur (word 216),9) s = y1 /\
           bignum_from_memory (word_add cur (word 288),9) s = x2 /\
           bignum_from_memory (word_add cur (word 360),9) s = y2 /\
           bignum_from_memory (cur3,9) s = x3 /\
           bignum_from_memory (word_add cur3 (word 72),9) s = y3 /\
           bignum_from_memory (nxt,9) s = nx0 /\
           bignum_from_memory (word_add nxt (word 144),9) s = nx1 /\
           bignum_from_memory (word_add nxt (word 288),9) s = nx2 /\
           bignum_from_memory (nxt3,9) s = nx3)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           p521_comb_begin (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) (&x3) (&y3) (&nx0) (&nx1) (&nx2) (&nx3) =
           (&(bignum_from_memory (word_add stackpointer (word 7240),9) s),&(bignum_from_memory (word_add stackpointer (word 7312),9) s),&(bignum_from_memory (word_add stackpointer (word 7384),9) s),&(bignum_from_memory (word_add stackpointer (word 7456),9) s),&(bignum_from_memory (word_add stackpointer (word 7528),9) s)))
      (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6216),1384);
                  memory :> bytes(word_sub stackpointer (word 120),120)])`;;
let c4_start_acts = [("sub","d0",4,6216);
 ("sub","d1",4,6288);
 ("mul","g",4,6360);
 ("sub","eA",4,6432);
 ("sub","eB",4,6504);
 ("sqr","FF",3,6576);
 ("mul","Am",4,6648);
 ("mul","Bm",4,6288);
 ("add","sA",4,6216);
 ("add","sB",4,6432);
 ("mul","Aw",4,6504);
 ("mul","Bw",4,6216);
 ("sub","d2",4,6432);
 ("sub","d3",4,6720);
 ("mul","FFF",4,6792);
 ("mul","dd",4,6576);
 ("sqr","Am2",3,6864);
 ("sqr","Bm2",3,6936);
 ("sub","XA",4,7008);
 ("sub","XB",4,6864);
 ("add","rA",4,6936);
 ("dsub","At",4,7080);
 ("add","rB",4,6504);
 ("dsub","Bt",4,7152);
 ("mul","An1",4,6216);
 ("mul","An2",4,6648);
 ("mul","Bn1",4,6936);
 ("mul","Bn2",4,6288);
 ("sub","H",4,6504);
 ("mul","k",4,6792);
 ("add","NA",4,7080);
 ("add","NB",4,6216);
 ("mul","gH",4,6288);
 ("sqr","kk",3,6360);
 ("sub","eR",4,6504);
 ("mul","Rm",4,6648);
 ("quad","q",3,6504);
 ("add","sR",4,6360);
 ("mul","Rw",4,6576);
 ("mul","qk",4,6360);
 ("dbl","Z",3,6504);
 ("mul","L0n",4,7456);
 ("sqr","Rm2",3,6288);
 ("sub","XR",4,7240);
 ("add","rR",4,6288);
 ("dsub","Rt",4,6216);
 ("mul","Rn1",4,6576);
 ("mul","Rn2",4,6216);
 ("mul","L1n",4,7528);
 ("mul","Fn",4,7384);
 ("add","NR",4,7312)];;
let c4_col_goal = `!cur nxt cur3 nxt3 xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3 pc stackpointer returnaddress.
     xS < p_521 /\
     nS < p_521 /\
     fS < p_521 /\
     l0 < p_521 /\
     l1 < p_521 /\
     x0 < p_521 /\
     y0 < p_521 /\
     x1 < p_521 /\
     y1 < p_521 /\
     x2 < p_521 /\
     y2 < p_521 /\
     x3 < p_521 /\
     y3 < p_521 /\
     nx0 < p_521 /\
     nx1 < p_521 /\
     nx2 < p_521 /\
     nx3 < p_521 /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_sub stackpointer (word 120),7728) /\
     nonoverlapping (cur,432) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (cur,432) (word_add stackpointer (word 6216),1384) /\
     nonoverlapping (nxt,432) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (nxt,432) (word_add stackpointer (word 6216),1384) /\
     nonoverlapping (cur3,144) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (cur3,144) (word_add stackpointer (word 6216),1384) /\
     nonoverlapping (nxt3,144) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (nxt3,144) (word_add stackpointer (word 6216),1384)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 1375) /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read RBP s = cur /\
           read R12 s = nxt /\
           read R13 s = cur3 /\
           read R14 s = nxt3 /\
           bignum_from_memory (word_add stackpointer (word 7240),9) s = xS /\
           bignum_from_memory (word_add stackpointer (word 7312),9) s = nS /\
           bignum_from_memory (word_add stackpointer (word 7384),9) s = fS /\
           bignum_from_memory (word_add stackpointer (word 7456),9) s = l0 /\
           bignum_from_memory (word_add stackpointer (word 7528),9) s = l1 /\
           bignum_from_memory (cur,9) s = x0 /\
           bignum_from_memory (word_add cur (word 72),9) s = y0 /\
           bignum_from_memory (word_add cur (word 144),9) s = x1 /\
           bignum_from_memory (word_add cur (word 216),9) s = y1 /\
           bignum_from_memory (word_add cur (word 288),9) s = x2 /\
           bignum_from_memory (word_add cur (word 360),9) s = y2 /\
           bignum_from_memory (cur3,9) s = x3 /\
           bignum_from_memory (word_add cur3 (word 72),9) s = y3 /\
           bignum_from_memory (nxt,9) s = nx0 /\
           bignum_from_memory (word_add nxt (word 144),9) s = nx1 /\
           bignum_from_memory (word_add nxt (word 288),9) s = nx2 /\
           bignum_from_memory (nxt3,9) s = nx3)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           p521_comb_col (&xS) (&nS) (&fS) (&l0) (&l1) (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) (&x3) (&y3) (&nx0) (&nx1) (&nx2) (&nx3) =
           (&(bignum_from_memory (word_add stackpointer (word 7240),9) s),&(bignum_from_memory (word_add stackpointer (word 7312),9) s),&(bignum_from_memory (word_add stackpointer (word 7384),9) s),&(bignum_from_memory (word_add stackpointer (word 7456),9) s),&(bignum_from_memory (word_add stackpointer (word 7528),9) s)))
      (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6216),1384);
                  memory :> bytes(word_sub stackpointer (word 120),120)])`;;
let c4_col_acts = [("sub","eA",4,6216);
 ("sub","eB",4,6288);
 ("sqr","FF",3,6360);
 ("mul","Am",4,6432);
 ("mul","Bm",4,6216);
 ("add","sA",4,6288);
 ("add","sB",4,6504);
 ("mul","Aw",4,6576);
 ("mul","Bw",4,6288);
 ("mul","FFF",4,6504);
 ("sqr","Am2",3,6360);
 ("sqr","Bm2",3,6648);
 ("sub","XA",4,6720);
 ("sub","XB",4,6360);
 ("add","rA",4,6648);
 ("dsub","At",4,6792);
 ("add","rB",4,6576);
 ("dsub","Bt",4,6864);
 ("mul","An1",4,6288);
 ("mul","An2",4,6432);
 ("mul","Bn1",4,6648);
 ("mul","Bn2",4,6216);
 ("sub","h0",4,6504);
 ("sub","h1",4,6576);
 ("mul","e",4,6792);
 ("add","NA",4,6864);
 ("add","NB",4,6288);
 ("sqr","ee",3,6216);
 ("sub","eU",4,6432);
 ("sub","eV",4,6648);
 ("mul","Um",4,6936);
 ("mul","Vm",4,6432);
 ("quad","W",3,6504);
 ("add","sU",4,6216);
 ("add","sV",4,6576);
 ("mul","Uw",4,6360);
 ("mul","Vw",4,6216);
 ("sub","d2",4,6576);
 ("sub","d3",4,6648);
 ("mul","We",4,6720);
 ("mul","dd",4,6504);
 ("sqr","Um2",3,7008);
 ("sqr","Vm2",3,7080);
 ("sub","XU",4,7152);
 ("sub","XV",4,7008);
 ("add","rU",4,7080);
 ("dsub","Ut",4,6864);
 ("add","rV",4,6360);
 ("dsub","Vt",4,6288);
 ("mul","Un1",4,6216);
 ("mul","Un2",4,6864);
 ("mul","Vn1",4,6936);
 ("mul","Vn2",4,6288);
 ("sub","H",4,6360);
 ("mul","Fe",4,6432);
 ("mul","k",4,6720);
 ("add","NU",4,6792);
 ("add","NV",4,6216);
 ("mul","FeH",4,6288);
 ("sqr","kk",3,6360);
 ("sub","eR",4,6432);
 ("mul","Rm",4,6864);
 ("quad","q",3,6432);
 ("add","sR",4,6360);
 ("mul","Rw",4,6504);
 ("quad","Z",3,6360);
 ("mul","qk",4,6288);
 ("mul","L0n",4,7456);
 ("sqr","Rm2",3,6432);
 ("sub","XR",4,7240);
 ("add","rR",4,6432);
 ("dsub","Rt",4,6216);
 ("mul","Rn1",4,6504);
 ("mul","Rn2",4,6216);
 ("mul","L1n",4,7528);
 ("mul","Fn",4,7384);
 ("add","NR",4,7312)];;
let c4_last_goal = `!cur cur3 xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 pc stackpointer returnaddress.
     xS < p_521 /\
     nS < p_521 /\
     fS < p_521 /\
     l0 < p_521 /\
     l1 < p_521 /\
     x0 < p_521 /\
     y0 < p_521 /\
     x1 < p_521 /\
     y1 < p_521 /\
     x2 < p_521 /\
     y2 < p_521 /\
     x3 < p_521 /\
     y3 < p_521 /\
     nonoverlapping (word pc,LENGTH p521_jscalarmulbase_routines_mc) (word_sub stackpointer (word 120),7728) /\
     nonoverlapping (cur,432) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (cur,432) (word_add stackpointer (word 6216),1384) /\
     nonoverlapping (cur3,144) (word_sub stackpointer (word 120),120) /\
     nonoverlapping (cur3,144) (word_add stackpointer (word 6216),1384)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p521_jscalarmulbase_routines_mc /\
           read RIP s = word(pc + 3482) /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read RBP s = cur /\
           read R13 s = cur3 /\
           bignum_from_memory (word_add stackpointer (word 7240),9) s = xS /\
           bignum_from_memory (word_add stackpointer (word 7312),9) s = nS /\
           bignum_from_memory (word_add stackpointer (word 7384),9) s = fS /\
           bignum_from_memory (word_add stackpointer (word 7456),9) s = l0 /\
           bignum_from_memory (word_add stackpointer (word 7528),9) s = l1 /\
           bignum_from_memory (cur,9) s = x0 /\
           bignum_from_memory (word_add cur (word 72),9) s = y0 /\
           bignum_from_memory (word_add cur (word 144),9) s = x1 /\
           bignum_from_memory (word_add cur (word 216),9) s = y1 /\
           bignum_from_memory (word_add cur (word 288),9) s = x2 /\
           bignum_from_memory (word_add cur (word 360),9) s = y2 /\
           bignum_from_memory (cur3,9) s = x3 /\
           bignum_from_memory (word_add cur3 (word 72),9) s = y3)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           p521_comb_last (&xS) (&nS) (&fS) (&l0) (&l1) (&x0) (&y0) (&x1) (&y1) (&x2) (&y2) (&x3) (&y3) =
           (&(bignum_from_memory (word_add stackpointer (word 7240),9) s),&(bignum_from_memory (word_add stackpointer (word 7312),9) s),&(bignum_from_memory (word_add stackpointer (word 7384),9) s)))
      (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 6216),1384);
                  memory :> bytes(word_sub stackpointer (word 120),120)])`;;
let c4_last_acts = [("sub","eA",4,6216);
 ("sub","eB",4,6288);
 ("sqr","FF",3,6360);
 ("mul","Am",4,6432);
 ("mul","Bm",4,6216);
 ("add","sA",4,6288);
 ("add","sB",4,6504);
 ("mul","Aw",4,6576);
 ("mul","Bw",4,6288);
 ("mul","FFF",4,6504);
 ("sqr","Am2",3,6360);
 ("sqr","Bm2",3,6648);
 ("sub","XA",4,6720);
 ("sub","XB",4,6360);
 ("add","rA",4,6648);
 ("dsub","At",4,6792);
 ("add","rB",4,6576);
 ("dsub","Bt",4,6864);
 ("mul","An1",4,6288);
 ("mul","An2",4,6432);
 ("mul","Bn1",4,6648);
 ("mul","Bn2",4,6216);
 ("sub","h0",4,6504);
 ("sub","h1",4,6576);
 ("mul","e",4,6792);
 ("add","NA",4,6864);
 ("add","NB",4,6288);
 ("sqr","ee",3,6216);
 ("sub","eU",4,6432);
 ("sub","eV",4,6648);
 ("mul","Um",4,6936);
 ("mul","Vm",4,6432);
 ("quad","W",3,6504);
 ("add","sU",4,6216);
 ("add","sV",4,6576);
 ("mul","Uw",4,6360);
 ("mul","Vw",4,6216);
 ("mul","We",4,6576);
 ("sqr","Um2",3,6504);
 ("sqr","Vm2",3,6648);
 ("sub","XU",4,6720);
 ("sub","XV",4,6504);
 ("add","rU",4,6648);
 ("dsub","Ut",4,6864);
 ("add","rV",4,6360);
 ("dsub","Vt",4,6288);
 ("mul","Un1",4,6216);
 ("mul","Un2",4,6864);
 ("mul","Vn1",4,6648);
 ("mul","Vn2",4,6288);
 ("sub","H",4,6360);
 ("sqr","HH",3,6432);
 ("quad","q",3,6576);
 ("add","sR",4,6432);
 ("mul","Rw",4,6504);
 ("add","NU",4,6432);
 ("add","NV",4,6216);
 ("mul","Fe",4,6288);
 ("mul","qk",4,6648);
 ("sub","eR",4,6576);
 ("sqr","Rm2",3,6720);
 ("sub","XR",4,7240);
 ("add","rR",4,6720);
 ("dsub","Rt",4,6216);
 ("mul","FeH",4,6432);
 ("mul","Rn1",4,6288);
 ("mul","Rn2",4,6216);
 ("quad","Z",3,7384);
 ("add","NR",4,7312)];;
let C4_COLUMN_TAC def acts =
  W(fun (asl,w) ->
    let vs = fst(strip_forall w) in
    let n = index `pc:num` vs in
    MAP_EVERY X_GEN_TAC (fst(chop_list (n+1) vs))) THEN
  WORD_FORALL_OFFSET_TAC 120 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P521_JSCALARMULBASE_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (op,d,ns,toff) ->
     C4_COL_ACTION_TAC P521_JSCALARMULBASE_ROUTINES_EXEC c4_blob_call_tacs (op,d,ns,toff+120)) acts THEN
  W(fun (asl,w) -> X86_STEPS_TAC P521_JSCALARMULBASE_ROUTINES_EXEC [c4_state_num (asl,w) + 1]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let args = snd(strip_comb(lhs w)) in
    MATCH_ACCEPT_TAC(P521_COMB_LET_MATCH def args (map snd asl)));;

let C4_COLUMN_TOP = time prove(c4_start_goal, C4_COLUMN_TAC p521_comb_begin c4_start_acts);;
let C4_COLUMN = time prove(c4_col_goal, C4_COLUMN_TAC p521_comb_col c4_col_acts);;
let C4_COLUMN_LAST = time prove(c4_last_goal, C4_COLUMN_TAC p521_comb_last c4_last_acts);;

(* ------------------------------------------------------------------------- *)
(* The recoding of the scalar.                                               *)
(* ------------------------------------------------------------------------- *)

let c4_scalar_goal = `!pc tables stackpointer res scalar n.
    nonoverlapping (word pc,LENGTH(p521_jscalarmulbase_tmc pc tables)) (stackpointer,7896) /\
    nonoverlapping (scalar,72) (stackpointer,7896)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) (p521_jscalarmulbase_tmc pc tables) /\
          read RIP s = word(pc + 17) /\
          read RSP s = word_add stackpointer (word 128) /\
          C_ARGUMENTS [res; scalar] s /\
          bignum_from_memory (scalar,9) s = n)
     (\s. read RIP s = word(pc + 558) /\
          read RSP s = word_add stackpointer (word 128) /\
          read (memory :> bytes(word_add stackpointer (word 6336),72)) s = p521_comb_b n /\
          read (memory :> bytes64 (word_add stackpointer (word 7872))) s = res /\
          read (memory :> bytes64 (word_add stackpointer (word 7880))) s =
            (if p521_comb_flip n then word 18446744073709551615 else word 0))
     (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R13; R14; R15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(stackpointer,7896)])`;;

(* The scalar preparation: k = n MOD n_521, K = p521_comb_kodd n, the fold
   mask, B = p521_comb_b n at stackpointer + 6336 (main code tmc 17..558). *)

let C4_MODN_SHARP = time (X86_SIMD_SHARPEN_RULE BIGNUM_MOD_N521_9_NOIBT_SUBROUTINE_CORRECT)
  (X86_PROMOTE_RETURN_NOSTACK_TAC bignum_mod_n521_9_tmc BIGNUM_MOD_N521_9_CORRECT);;

let c4_main_modn_off = 19478;;

let C4_MAIN_MODN_TAC =
  X86_SUBROUTINE_SIM_TAC
   (SPECL [`pc:num`; `tables:num`] p521_jscalarmulbase_tmc,
    P521_JSCALARMULBASE_EXEC,c4_main_modn_off,bignum_mod_n521_9_tmc,
    C4_MODN_SHARP)
   [`read RDI s`; `read RSI s`; `read(memory :> bytes(read RSI s,8 * 9)) s`;
    mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral c4_main_modn_off);
    `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let P521_C4_SHIFT1 = prove
 (`!s0 s1 s2 s3 s4 s5 s6 s7 s8:int64.
     bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6; s7; s8] < 2 EXP 521
     ==> bignum_of_wordlist
          [word_subword (word_join s1 s0:int128) (1,64);
           word_subword (word_join s2 s1:int128) (1,64);
           word_subword (word_join s3 s2:int128) (1,64);
           word_subword (word_join s4 s3:int128) (1,64);
           word_subword (word_join s5 s4:int128) (1,64);
           word_subword (word_join s6 s5:int128) (1,64);
           word_subword (word_join s7 s6:int128) (1,64);
           word_subword (word_join s8 s7:int128) (1,64);
           word_or (word_ushr s8 1) (word 32768)] =
         bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6; s7; s8] DIV 2 +
         2 EXP 527`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(s8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `x < 2 EXP 521 ==> x DIV 2 EXP 512 < 2 EXP 9`)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_or (word_ushr s8 1) (word 32768):int64) =
    val(word_ushr s8 1:int64) + 32768`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ARITH_RULE `32768 = 2 EXP 15`] THEN
      REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_USHR; BIT_WORD_POW2;
                  BIT_WORD_0; DIMINDEX_64] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `i = 15` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BIT_VAL] THEN
      ASM_SIMP_TAC[DIV_LT; ARITH_RULE `x < 2 EXP 9 ==> x < 2 EXP 16`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join s1 s0:int128) (1,64);
      word_subword (word_join s2 s1:int128) (1,64);
      word_subword (word_join s3 s2:int128) (1,64);
      word_subword (word_join s4 s3:int128) (1,64);
      word_subword (word_join s5 s4:int128) (1,64);
      word_subword (word_join s6 s5:int128) (1,64);
      word_subword (word_join s7 s6:int128) (1,64);
      word_subword (word_join s8 s7:int128) (1,64);
      word_ushr s8 1] =
    bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6; s7; s8] DIV 2`
  (SUBST1_TAC o SYM) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(s0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let P521_C4_KODD_LT = prove
 (`!n. p521_comb_kodd n < 2 EXP 521`,
  GEN_TAC THEN REWRITE_TAC[p521_comb_kodd] THEN
  MP_TAC(SPECL [`n:num`; `n_521`] MOD_LT_EQ) THEN
  REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let P521_C4_READ_BYTES32_LOW = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s =
                 word_zx(read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32`] THEN
  REWRITE_TAC[ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `MIN 4 4 = 4 /\ MIN 8 4 = 4`]);;

let P521_C4_EVEN_WORD = prove
 (`!(f0:int64) l.
     EVEN(bignum_of_wordlist (CONS f0 l)) <=> ~bit 0 f0`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
  REWRITE_TAC[BIT_LSB; NOT_ODD]);;

let C4_SCALAR_FIN_TAC =
  SUBGOAL_THEN
   `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8] < n_521`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s26` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `carry_s26 <=>
      n_521 < bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8]`
     SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
      REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s2; sum_s5; sum_s8; sum_s11; sum_s14; sum_s17;
                        sum_s20; sum_s23; sum_s26] =
    n_521 - bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
     `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8] <
      n_521`] THEN
    REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(val (word_neg (word_zx (word (bitval (~bit 0 k_0)):int32)):int64) = 0) <=>
    ~bit 0 (k_0:int64)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [BOOL_CASES_TAC `bit 0 (k_0:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [if ~bit 0 k_0 then sum_s2 else k_0; if ~bit 0 k_0 then sum_s5 else k_1;
      if ~bit 0 k_0 then sum_s8 else k_2; if ~bit 0 k_0 then sum_s11 else k_3;
      if ~bit 0 k_0 then sum_s14 else k_4; if ~bit 0 k_0 then sum_s17 else k_5;
      if ~bit 0 k_0 then sum_s20 else k_6; if ~bit 0 k_0 then sum_s23 else k_7;
      if ~bit 0 (k_0:int64) then sum_s26 else k_8] = p521_comb_kodd n`
  ASSUME_TAC THENL
   [REWRITE_TAC[p521_comb_kodd] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `n MOD n_521`)) THEN
    REWRITE_TAC[P521_C4_EVEN_WORD] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `72 = 8 * 9`] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) ->
      MP_TAC(SPECL
       [`if ~bit 0 (k_0:int64) then sum_s2 else k_0:int64`;
        `if ~bit 0 (k_0:int64) then sum_s5 else k_1:int64`;
        `if ~bit 0 (k_0:int64) then sum_s8 else k_2:int64`;
        `if ~bit 0 (k_0:int64) then sum_s11 else k_3:int64`;
        `if ~bit 0 (k_0:int64) then sum_s14 else k_4:int64`;
        `if ~bit 0 (k_0:int64) then sum_s17 else k_5:int64`;
        `if ~bit 0 (k_0:int64) then sum_s20 else k_6:int64`;
        `if ~bit 0 (k_0:int64) then sum_s23 else k_7:int64`;
        `if ~bit 0 (k_0:int64) then sum_s26 else k_8:int64`] P521_C4_SHIFT1)) THEN
    ASM_REWRITE_TAC[P521_C4_KODD_LT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[p521_comb_b];
    REWRITE_TAC[p521_comb_flip] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `n MOD n_521`)) THEN
    REWRITE_TAC[P521_C4_EVEN_WORD] THEN
    BOOL_CASES_TAC `bit 0 (k_0:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV))];;

let C4_SCALAR = time prove
 (c4_scalar_goal,
  let exec = P521_JSCALARMULBASE_EXEC in
  REWRITE_TAC[fst exec] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_SEQUENCE_TAC `pc + 38`
   `\s. read RSP s = word_add stackpointer (word 128) /\
        read (memory :> bytes64 (word_add stackpointer (word 7872))) s = res /\
        read (memory :> bytes(word_add stackpointer (word 6336),8 * 9)) s =
        n MOD n_521` THEN
  CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--3) THEN
    C4_MAIN_MODN_TAC 4 THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "k_"
   `read (memory :> bytes(word_add stackpointer (word 6336),8 * 9)) s0` THEN
  MP_TAC(SPECL [`word_add stackpointer (word 6336):int64`; `s0:x86state`]
               P521_C4_READ_BYTES32_LOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X86_ACCSTEPS_TAC exec [2;5;8;11;14;17;20;23;26] (1--70) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_NOT;
                              DIMINDEX_32; DIMINDEX_64; ARITH]) THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_NOT; DIMINDEX_32;
              DIMINDEX_64; ARITH] THEN
  C4_SCALAR_FIN_TAC);;

(* ------------------------------------------------------------------------- *)
(* The table: its byte planes, and the lanes of the passes as the            *)
(* entries of the comb.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The byte-plane layout of the tables (machine-independent). For a table of
   N = 16 * G entries l (pairs (x,y)): the planes x64, x65, y64, y65 (byte 64
   or 65 of each x or y, N bytes each), then for each byte b < 64 and each
   group g < G of 16 entries, the bytes b of the 16 x values and then of the
   16 y values. 132 N bytes. *)

let p521_c4_lconcat = define
 `p521_c4_lconcat ([]:(A list)list) = [] /\
  p521_c4_lconcat (CONS (h:A list) t) = APPEND h (p521_c4_lconcat t)`;;

let p521_c4_byte = new_definition
 `p521_c4_byte b c = (word((c DIV 2 EXP (8 * b)) MOD 256):byte)`;;

let p521_c4_groups = new_definition
 `p521_c4_groups G (l:(num#num)list) =
    MAP (\g. SUB_LIST(16 * g,16) l) (list_of_seq (\g. g) G)`;;

let p521_c4_planes = new_definition
 `p521_c4_planes G (l:(num#num)list) =
    APPEND (MAP (\c. p521_c4_byte 64 (FST c)) l)
     (APPEND (MAP (\c. p521_c4_byte 65 (FST c)) l)
       (APPEND (MAP (\c. p521_c4_byte 64 (SND c)) l)
         (APPEND (MAP (\c. p521_c4_byte 65 (SND c)) l)
           (p521_c4_lconcat
             (MAP (\b. p521_c4_lconcat
                        (MAP (\gl. APPEND (MAP (\c. p521_c4_byte b (FST c)) gl)
                                          (MAP (\c. p521_c4_byte b (SND c)) gl))
                             (p521_c4_groups G l)))
                  (list_of_seq (\b. b) 64))))))`;;

let P521_C4_LENGTH_LCONCAT = prove
 (`!m (ls:(A list)list).
        ALL (\x. LENGTH x = m) ls
          ==> LENGTH (p521_c4_lconcat ls) = m * LENGTH ls`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[p521_c4_lconcat; ALL; LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

let P521_C4_EL_LCONCAT = prove
 (`!m (ls:(A list)list) b e.
        ALL (\x. LENGTH x = m) ls /\ b < LENGTH ls /\ e < m
        ==> EL (m * b + e) (p521_c4_lconcat ls) = EL e (EL b ls)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[ALL; p521_c4_lconcat] THEN
  X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EL; HD];
    REWRITE_TAC[ARITH_RULE `~(m * SUC b + e < m)`;
                ARITH_RULE `(m * SUC b + e) - m = m * b + e`; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < SUC (LENGTH (t:(A list)list))` THEN ARITH_TAC]);;

let P521_C4_EL_SUB_LIST = prove
 (`!(l:A list) k n e. e < n /\ k + n <= LENGTH l
                      ==> EL e (SUB_LIST(k,n) l) = EL (k + e) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THENL
   [ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT] THEN INDUCT_TAC THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; EL; HD; TL; ADD_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `e:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN
    REWRITE_TAC[ADD_CLAUSES; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let P521_C4_NUM_OF_BYTELIST_BYTE = prove
 (`!l k. k < LENGTH l
         ==> (num_of_bytelist l DIV 2 EXP (8 * k)) MOD 256 = val(EL k l:byte)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[num_of_bytelist; EL; HD; TL; LT_SUC] THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a + 256 * b = b * 256 + a`] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
     (ASSUME `k < LENGTH(t:byte list)`))]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `8 * SUC k = 8 + 8 * k`; EXP_ADD; GSYM DIV_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(h:byte)` THEN
    MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC]);;

let P521_C4_LENGTH_GROUPS = prove
 (`!G l. LENGTH(p521_c4_groups G l) = G`,
  REWRITE_TAC[p521_c4_groups; LENGTH_MAP; LENGTH_LIST_OF_SEQ]);;

let P521_C4_EL_GROUPS = prove
 (`!G l g. g < G ==> EL g (p521_c4_groups G l) = SUB_LIST(16 * g,16) l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_c4_groups] THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let P521_C4_ALL_GROUPS = prove
 (`!G (l:(num#num)list). LENGTH l = 16 * G
         ==> ALL (\x. LENGTH x = 16) (p521_c4_groups G l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_EL; P521_C4_LENGTH_GROUPS] THEN
  X_GEN_TAC `g:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[P521_C4_EL_GROUPS] THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC);;

let P521_C4_ALL_BLOCKS = prove
 (`!G (l:(num#num)list) b. LENGTH l = 16 * G
       ==> ALL (\x. LENGTH x = 32)
            (MAP (\gl. APPEND (MAP (\c. p521_c4_byte b (FST c)) gl)
                              (MAP (\c. p521_c4_byte b (SND c)) gl))
                 (p521_c4_groups G l))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ALL_MAP; o_DEF; LENGTH_APPEND; LENGTH_MAP] THEN
  MP_TAC(SPECL [`G:num`; `l:(num#num)list`] P521_C4_ALL_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
  SIMP_TAC[] THEN ARITH_TAC);;

let P521_C4_LENGTH_PLANES_BODY = prove
 (`!G (l:(num#num)list) b. LENGTH l = 16 * G
       ==> LENGTH (p521_c4_lconcat
                    (MAP (\gl. APPEND (MAP (\c. p521_c4_byte b (FST c)) gl)
                                      (MAP (\c. p521_c4_byte b (SND c)) gl))
                         (p521_c4_groups G l))) = 32 * G`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`32`; rand(rand(lhand w))]
                     P521_C4_LENGTH_LCONCAT)) THEN
  ASM_SIMP_TAC[P521_C4_ALL_BLOCKS; LENGTH_MAP; P521_C4_LENGTH_GROUPS]);;

let P521_C4_EL_APPEND4 = prove
 (`!(A:B list) B C D L n k.
        LENGTH A = n /\ LENGTH B = n /\ LENGTH C = n /\ LENGTH D = n
        ==> EL (4 * n + k) (APPEND A (APPEND B (APPEND C (APPEND D L)))) =
            EL k L`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EL_APPEND] THEN
  REWRITE_TAC[ARITH_RULE `~(4 * n + k < n)`;
              ARITH_RULE `(4 * n + k) - n = 3 * n + k`;
              ARITH_RULE `~(3 * n + k < n)`;
              ARITH_RULE `(3 * n + k) - n = 2 * n + k`;
              ARITH_RULE `~(2 * n + k < n)`;
              ARITH_RULE `(2 * n + k) - n = n + k`;
              ARITH_RULE `~(n + k < n)`;
              ARITH_RULE `(n + k) - n = k`]);;

let P521_C4_EL_PLANES_BODY = prove
 (`!G (l:(num#num)list) b g i.
     LENGTH l = 16 * G /\ b < 64 /\ g < G /\ i < 32
     ==> EL (32 * G * b + 32 * g + i)
            (p521_c4_lconcat
             (MAP (\b. p521_c4_lconcat
                        (MAP (\gl. APPEND (MAP (\c. p521_c4_byte b (FST c)) gl)
                                          (MAP (\c. p521_c4_byte b (SND c)) gl))
                             (p521_c4_groups G l)))
                  (list_of_seq (\b. b) 64))) =
         EL i (APPEND (MAP (\c. p521_c4_byte b (FST c)) (SUB_LIST(16 * g,16) l))
                      (MAP (\c. p521_c4_byte b (SND c)) (SUB_LIST(16 * g,16) l)))`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`32 * G`; rand(rand(lhand w)); `b:num`; `32 * g + i`]
                     P521_C4_EL_LCONCAT)) THEN
  REWRITE_TAC[GSYM MULT_ASSOC; LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL_MAP; o_DEF] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[P521_C4_LENGTH_PLANES_BODY];
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`32`; rand(rand(lhand w)); `g:num`; `i:num`]
                     P521_C4_EL_LCONCAT)) THEN
  ASM_SIMP_TAC[P521_C4_ALL_BLOCKS; LENGTH_MAP; P521_C4_LENGTH_GROUPS] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EL_MAP; P521_C4_LENGTH_GROUPS; P521_C4_EL_GROUPS]);;

let P521_C4_EL_PLANES = prove
 (`!G (l:(num#num)list) b e.
     LENGTH l = 16 * G /\ b < 64 /\ e < 16 * G
     ==> EL (64 * G + 32 * G * b + 32 * (e DIV 16) + e MOD 16)
            (p521_c4_planes G l) =
         p521_c4_byte b (FST(EL e l)) /\
         EL (64 * G + 32 * G * b + 32 * (e DIV 16) + 16 + e MOD 16)
            (p521_c4_planes G l) =
         p521_c4_byte b (SND(EL e l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `e DIV 16 < G /\ e MOD 16 < 16 /\ e MOD 16 < 32 /\ 16 + e MOD 16 < 32 /\
                16 * (e DIV 16) + e MOD 16 = e /\
                16 * (e DIV 16) + 16 <= LENGTH(l:(num#num)list)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`e:num`; `16`] DIVISION) THEN
    SUBGOAL_THEN `e DIV 16 < G` MP_TAC THENL
     [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[p521_c4_planes; ARITH_RULE `64 * G + x = 4 * (16 * G) + x`] THEN
  ASM_SIMP_TAC[P521_C4_EL_APPEND4; LENGTH_MAP] THEN
  ASM_SIMP_TAC[P521_C4_EL_PLANES_BODY] THEN
  REWRITE_TAC[EL_APPEND; LENGTH_MAP; LENGTH_SUB_LIST] THEN
  SUBGOAL_THEN `MIN 16 (LENGTH(l:(num#num)list) - 16 * e DIV 16) = 16`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(16 + x < 16) /\ (16 + x) - 16 = x`] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(16 * e DIV 16,16) (l:(num#num)list)) = 16`
  ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP] THEN
  SUBGOAL_THEN `EL (e MOD 16) (SUB_LIST(16 * e DIV 16,16) l):num#num = EL e l`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:(num#num)list`; `16 * e DIV 16`; `16`; `e MOD 16`]
      P521_C4_EL_SUB_LIST) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

let P521_C4_EL_PLANES_TOP = prove
 (`!G (l:(num#num)list) e.
     LENGTH l = 16 * G /\ e < 16 * G
     ==> EL e (p521_c4_planes G l) = p521_c4_byte 64 (FST(EL e l)) /\
         EL (16 * G + e) (p521_c4_planes G l) = p521_c4_byte 65 (FST(EL e l)) /\
         EL (32 * G + e) (p521_c4_planes G l) = p521_c4_byte 64 (SND(EL e l)) /\
         EL (48 * G + e) (p521_c4_planes G l) = p521_c4_byte 65 (SND(EL e l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p521_c4_planes; EL_APPEND] THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN
  ASM_SIMP_TAC[ARITH_RULE `e < 16 * G ==> ~(16 * G + e < 16 * G) /\
                                         ~(32 * G + e < 16 * G) /\
                                         ~(48 * G + e < 16 * G) /\
                                         (16 * G + e) - 16 * G = e /\
                                         (32 * G + e) - 16 * G = 16 * G + e /\
                                         (48 * G + e) - 16 * G = 32 * G + e /\
                                         (16 * G + e) - 16 * G = e`] THEN
  ASM_SIMP_TAC[EL_MAP]);;

let P521_C4_LENGTH_PLANES = prove
 (`!G (l:(num#num)list). LENGTH l = 16 * G
     ==> LENGTH (p521_c4_planes G l) = 2112 * G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_c4_planes; LENGTH_APPEND; LENGTH_MAP] THEN
  W(fun (asl,w) ->
     let tm = find_term (fun t -> is_comb t && is_const(rator t) &&
                         fst(dest_const(rator t)) = "p521_c4_lconcat") w in
     MP_TAC(ISPECL [`32 * G`; rand tm] P521_C4_LENGTH_LCONCAT)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ; P521_C4_LENGTH_PLANES_BODY];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
    ARITH_TAC]);;

(* The table data as the byte planes of the four tables of p521_comb_tab,
   then the 416 constant bytes of the passes. *)

(* Bytes of numerals: c = k + 256 * c' from the 8 low bits of the numeral
   (256 lemmas), and the chain c DIV 2^(8b) of the 66 bytes. *)

let c4_bit8_lemmas =
  let rvar = `r:num` and b0 = `BIT0` and b1 = `BIT1` and nm = `NUMERAL`
  and pl = `(+):num->num->num` and ml = `( * ):num->num->num` in
  let mk k =
    let rec build i t = if i < 0 then t else
      build (i - 1) (mk_comb((if (k lsr i) land 1 = 1 then b1 else b0), t)) in
    let lhs = mk_comb(nm, build 7 rvar) in
    let rhs = mk_binop pl (mk_small_numeral k)
               (mk_binop ml `256` (mk_comb(nm, rvar))) in
    prove(mk_forall(rvar, mk_eq(lhs, rhs)),
          GEN_TAC THEN REWRITE_TAC[BIT0_THM; BIT1_THM] THEN ARITH_TAC) in
  Array.init 256 mk;;

let c4_lt256 =
  Array.init 256 (fun k -> EQT_ELIM(NUM_LT_CONV(mk_binop `(<):num->num->bool`
                                                 (mk_small_numeral k) `256`)));;

let c4_eight_b =
  Array.init 66 (fun b -> NUM_MULT_CONV(mk_binop `( * ):num->num->num` `8`
                                          (mk_small_numeral b)));;

let C4_LOWBYTE_EQ =
  let pl = `(+):num->num->num` and z = `256 * 0` in
  fun ct ->
  let rec bits t acc n =
    if n = 8 then Some(List.rev acc, t) else
    match t with
      Comb(Const("BIT0",_),t') -> bits t' (0::acc) (n + 1)
    | Comb(Const("BIT1",_),t') -> bits t' (1::acc) (n + 1)
    | _ -> None in
  match ct with
    Comb(Const("NUMERAL",_),t) ->
      (match bits t [] 0 with
         Some(bs, r) ->
           let k = itlist (fun b a -> 2 * a + b) bs 0 in
           SPEC r c4_bit8_lemmas.(k)
       | None -> SYM(NUM_REDUCE_CONV(mk_binop pl ct z)))
  | _ -> failwith "C4_LOWBYTE_EQ";;

let P521_C4_DIVMOD_STEP = prove
 (`!c x n k. c DIV 2 EXP n = k + 256 * x /\ k < 256
             ==> (c DIV 2 EXP n) MOD 256 = k /\ c DIV 2 EXP (n + 8) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[ARITH_RULE `k + 256 * x = x * 256 + k`] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; MOD_LT; DIV_LT; ARITH_EQ; ADD_CLAUSES]);;

let P521_C4_DIV_EXP0 = prove
 (`!c. c DIV 2 EXP 0 = c`,
  REWRITE_TAC[EXP; DIV_1]);;

let P521_C4_BYTE_DIVMOD = prove
 (`!b c n k. 8 * b = n /\ (c DIV 2 EXP n) MOD 256 = k
             ==> p521_c4_byte b c = word k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[p521_c4_byte]);;

let c4_byte_tbl : (int, (term * thm array) list) Hashtbl.t = Hashtbl.create 3000;;

let C4_COORD_BYTE_THMS =
  let cv = `c:num` and xv = `x:num` and nv = `n:num` and kv = `k:num`
  and bv = `b:num` in
  let sspec = SPEC_ALL P521_C4_DIVMOD_STEP
  and bspec = SPEC_ALL P521_C4_BYTE_DIVMOD in
  fun ct ->
  let h = Hashtbl.hash_param 80 300 ct in
  let bucket = try Hashtbl.find c4_byte_tbl h with Not_found -> [] in
  try assoc ct bucket with Failure _ ->
  let arr = Array.make 66 TRUTH in
  let rec loop b dth =
    if b > 65 then () else
    let eq = C4_LOWBYTE_EQ (rhs(concl dth)) in
    let dth' = TRANS dth eq in
    let r = rhs(concl dth') in
    let kt = lhand r and nt = rand(rand(lhs(concl dth'))) in
    let th = MP (INST [ct,cv; rand(rand r),xv; nt,nv; kt,kv] sspec)
                (CONJ dth' c4_lt256.(dest_small_numeral kt)) in
    let mth,nth = CONJ_PAIR th in
    arr.(b) <- MP (INST [mk_small_numeral b,bv; ct,cv; nt,nv; kt,kv] bspec)
                  (CONJ c4_eight_b.(b) mth);
    loop (b + 1) (CONV_RULE(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV))) nth) in
  loop 0 (SPEC ct P521_C4_DIV_EXP0);
  Hashtbl.replace c4_byte_tbl h ((ct,arr)::bucket); arr;;

let P521_C4_BYTE_CONV tm =
  match tm with
    Comb(Comb(Const("p521_c4_byte",_),bt),ct) ->
      (C4_COORD_BYTE_THMS ct).(dest_small_numeral bt)
  | _ -> failwith "P521_C4_BYTE_CONV";;

(* Conversions on explicit lists. *)

let P521_C4_MAP_CONV (elconv:conv) : conv =
  let conv0 = GEN_REWRITE_CONV I [CONJUNCT1 MAP]
  and conv1 = GEN_REWRITE_CONV I [CONJUNCT2 MAP] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC COMB2_CONV (RAND_CONV elconv) conv)) tm in
  conv;;

let P521_C4_APPEND_CONV : conv =
  let conv0 = GEN_REWRITE_CONV I [CONJUNCT1 APPEND]
  and conv1 = GEN_REWRITE_CONV I [CONJUNCT2 APPEND] in
  let rec conv tm = (conv0 ORELSEC (conv1 THENC RAND_CONV conv)) tm in
  conv;;

let P521_C4_LCONCAT_CONV : conv =
  let conv0 = GEN_REWRITE_CONV I [CONJUNCT1 p521_c4_lconcat]
  and conv1 = GEN_REWRITE_CONV I [CONJUNCT2 p521_c4_lconcat] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC RAND_CONV conv THENC P521_C4_APPEND_CONV)) tm in
  conv;;

(* p521_c4_planes G l, G a numeral and l an explicit list of pairs of
   numerals: to an explicit byte list. *)

let P521_C4_PLANES_CONV : conv =
  let fstconv = REWR_CONV FST ORELSEC REWR_CONV SND in
  let elconv = BETA_CONV THENC RAND_CONV fstconv THENC P521_C4_BYTE_CONV in
  let groupsconv =
    REWR_CONV p521_c4_groups THENC
    RAND_CONV LIST_OF_SEQ_CONV THENC
    P521_C4_MAP_CONV (BETA_CONV THENC
                      LAND_CONV(LAND_CONV NUM_MULT_CONV) THENC SUB_LIST_CONV) in
  let blockconv =
    BETA_CONV THENC
    BINOP_CONV(P521_C4_MAP_CONV elconv) THENC P521_C4_APPEND_CONV in
  let bconv =
    BETA_CONV THENC RAND_CONV(P521_C4_MAP_CONV blockconv) THENC
    P521_C4_LCONCAT_CONV in
  let is_groups t = is_comb t && is_comb(rator t) &&
                    (try fst(dest_const(rator(rator t))) = "p521_c4_groups"
                     with Failure _ -> false) in
  fun tm ->
    let th0 = REWR_CONV p521_c4_planes tm in
    let gth = groupsconv (find_term is_groups (rhs(concl th0))) in
    let th1 = CONV_RULE(RAND_CONV(PURE_REWRITE_CONV[gth])) th0 in
    CONV_RULE(RAND_CONV
     (funpow 4 RAND_CONV
       (RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV THENC P521_C4_MAP_CONV bconv) THENC
        P521_C4_LCONCAT_CONV) THENC
      funpow 3 RAND_CONV (LAND_CONV(P521_C4_MAP_CONV elconv)) THENC
      funpow 2 RAND_CONV (LAND_CONV(P521_C4_MAP_CONV elconv)) THENC
      RAND_CONV (LAND_CONV(P521_C4_MAP_CONV elconv)) THENC
      LAND_CONV(P521_C4_MAP_CONV elconv) THENC
      funpow 3 RAND_CONV P521_C4_APPEND_CONV THENC
      funpow 2 RAND_CONV P521_C4_APPEND_CONV THENC
      RAND_CONV P521_C4_APPEND_CONV THENC
      P521_C4_APPEND_CONV)) th1;;

(* The table split. *)

let c4_table_consts_tm =
  let rec drop n l = if n = 0 then l else drop (n - 1) (tl l) in
  mk_list(drop 84480 (dest_list(rhs(concl p521_jscalarmulbase_table_data))),
          `:byte`);;

let c4_table_planes_tms =
  map (fun (g,k,n) ->
    subst [mk_small_numeral g,`g:num`; mk_small_numeral k,`k:num`;
           mk_small_numeral n,`n:num`]
     `p521_c4_planes g (SUB_LIST(k,n) p521_comb_tab)`)
   [8,0,128; 8,128,128; 8,256,128; 16,384,256];;

let c4_table_split_rhs =
  itlist (fun p r -> mk_binop `APPEND:byte list->byte list->byte list` p r)
         c4_table_planes_tms c4_table_consts_tm;;

let P521_JSCALARMULBASE_TABLE_SPLIT = time prove
 (mk_eq(`p521_jscalarmulbase_table_data`, c4_table_split_rhs),
  let pconv = RAND_CONV(RAND_CONV(REWR_CONV p521_comb_tab) THENC SUB_LIST_CONV) THENC
              P521_C4_PLANES_CONV in
  CONV_TAC(RAND_CONV
   (LAND_CONV pconv THENC
    RAND_CONV(LAND_CONV pconv THENC
              RAND_CONV(LAND_CONV pconv THENC
                        RAND_CONV(LAND_CONV pconv THENC P521_C4_APPEND_CONV) THENC
                        P521_C4_APPEND_CONV) THENC
              P521_C4_APPEND_CONV) THENC
    P521_C4_APPEND_CONV)) THEN
  REWRITE_TAC[p521_jscalarmulbase_table_data]);;

(* The lanes of the passes in terms of the table entries. *)

let P521_C4_VAL_BYTE = prove
 (`!b c. val(p521_c4_byte b c) = (c DIV 2 EXP (8 * b)) MOD 256`,
  REWRITE_TAC[p521_c4_byte; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let P521_C4_VAL_CHUNK_BYTELIST = prove
 (`!l k. k < LENGTH l
         ==> val(p521_c4_chunk (num_of_bytelist l) k:byte) = val(EL k l:byte)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_c4_chunk; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[P521_C4_NUM_OF_BYTELIST_BYTE]);;

let P521_C4_CHUNK_PLANES = prove
 (`!G (l:(num#num)list) b e.
     LENGTH l = 16 * G /\ b < 64 /\ e < 16 * G
     ==> val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l))
              (64 * G + 32 * G * b + 32 * (e DIV 16) + e MOD 16):byte) =
         (FST(EL e l) DIV 2 EXP (8 * b)) MOD 256 /\
         val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l))
              (64 * G + 32 * G * b + 32 * (e DIV 16) + 16 + e MOD 16):byte) =
         (SND(EL e l) DIV 2 EXP (8 * b)) MOD 256`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `e DIV 16 < G /\ e MOD 16 < 16` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC;
                    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `b <= 63 /\ e DIV 16 + 1 <= G` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `32 * G * b <= 32 * G * 63` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL; MULT_ASSOC]; ALL_TAC] THEN
  ASM_SIMP_TAC[P521_C4_VAL_CHUNK_BYTELIST; P521_C4_LENGTH_PLANES;
               ARITH_RULE `32 * G * b <= 32 * G * 63 /\ e DIV 16 + 1 <= G /\
                           x < 16 ==> 64 * G + 32 * G * b + 32 * e DIV 16 + x < 2112 * G /\
                                      64 * G + 32 * G * b + 32 * e DIV 16 + 16 + x < 2112 * G`] THEN
  ASM_SIMP_TAC[P521_C4_EL_PLANES; P521_C4_VAL_BYTE]);;

let P521_C4_CHUNK_PLANES_TOP = prove
 (`!G (l:(num#num)list) e.
     LENGTH l = 16 * G /\ e < 16 * G
     ==> val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l)) e:byte) =
         (FST(EL e l) DIV 2 EXP 512) MOD 256 /\
         val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l)) (16 * G + e):byte) =
         (FST(EL e l) DIV 2 EXP 520) MOD 256 /\
         val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l)) (32 * G + e):byte) =
         (SND(EL e l) DIV 2 EXP 512) MOD 256 /\
         val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l)) (48 * G + e):byte) =
         (SND(EL e l) DIV 2 EXP 520) MOD 256`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[P521_C4_VAL_CHUNK_BYTELIST; P521_C4_LENGTH_PLANES;
               ARITH_RULE `e < 16 * G ==> e < 2112 * G /\ 16 * G + e < 2112 * G /\
                                          32 * G + e < 2112 * G /\ 48 * G + e < 2112 * G`] THEN
  ASM_SIMP_TAC[P521_C4_EL_PLANES_TOP; P521_C4_VAL_BYTE] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P521_C4_VAL_JOINS = prove
 (`(!(h:byte) (l:byte). val(word_join h l:(16)word) = 2 EXP 8 * val h + val l) /\
   (!(h:(16)word) (l:(16)word). val(word_join h l:(32)word) = 2 EXP 16 * val h + val l) /\
   (!(h:(32)word) (l:(32)word). val(word_join h l:(64)word) = 2 EXP 32 * val h + val l) /\
   (!(h:(64)word) (l:(64)word). val(word_join h l:(128)word) = 2 EXP 64 * val h + val l)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_JOIN_SIMPLE o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let P521_C4_JOIN16_SUM = prove
 (`!f:num->num.
     2 EXP 64 *
     (2 EXP 32 * (2 EXP 16 * (2 EXP 8 * f 15 + f 14) + 2 EXP 8 * f 13 + f 12) +
      2 EXP 16 * (2 EXP 8 * f 11 + f 10) + 2 EXP 8 * f 9 + f 8) +
     2 EXP 32 * (2 EXP 16 * (2 EXP 8 * f 7 + f 6) + 2 EXP 8 * f 5 + f 4) +
     2 EXP 16 * (2 EXP 8 * f 3 + f 2) + 2 EXP 8 * f 1 + f 0 =
     nsum(0..15) (\i. 2 EXP (8 * i) * f i)`,
  GEN_TAC THEN CONV_TAC(RAND_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_C4_XBLK_SUM = prove
 (`!t N e k. val(p521_c4_xblk t N e k) =
     nsum(0..15) (\i. 2 EXP (8 * i) *
       val(p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + i) +
                            32 * (e DIV 16) + e MOD 16):byte))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_c4_xblk; P521_C4_VAL_JOINS] THEN
  W(fun (asl,w) ->
    let f = mk_abs(`i:num`,
      mk_comb(`val:byte->num`,
       subst [`i:num`,`ii:num`]
        `p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + ii) +
                          32 * (e DIV 16) + e MOD 16):byte`)) in
    MP_TAC(BETA_RULE(SPEC f P521_C4_JOIN16_SUM))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let P521_C4_BYTES_SUM = prove
 (`!x n. nsum(0..n) (\b. ((x DIV 2 EXP (8 * b)) MOD 256) * 2 EXP (8 * b)) =
         x MOD 2 EXP (8 * (n + 1))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG] THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[LE_0] THEN
    REWRITE_TAC[ARITH_RULE `8 * (SUC n + 1) = 8 * (n + 1) + 8`; EXP_ADD] THEN
    REWRITE_TAC[MOD_MULT_MOD] THEN
    REWRITE_TAC[ARITH_RULE `SUC n = n + 1`; ARITH_RULE `2 EXP 8 = 256`] THEN
    ARITH_TAC]);;

let P521_C4_DIV16_MULT = ARITH_RULE `!G. (16 * G) DIV 16 = G`;;

let P521_C4_XBLK_PLANES = prove
 (`!G (l:(num#num)list) e k.
     LENGTH l = 16 * G /\ e < 16 * G /\ k < 4
     ==> val(p521_c4_xblk (num_of_bytelist (p521_c4_planes G l)) (16 * G) e k) =
         (FST(EL e l) DIV 2 EXP (128 * k)) MOD 2 EXP 128`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P521_C4_XBLK_SUM; P521_C4_DIV16_MULT] THEN
  TRANS_TAC EQ_TRANS
   `nsum(0..15) (\i. ((FST(EL e (l:(num#num)list)) DIV 2 EXP (128 * k) DIV
                       2 EXP (8 * i)) MOD 256) * 2 EXP (8 * i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`G:num`; `l:(num#num)list`; `16 * k + i`; `e:num`]
                 P521_C4_CHUNK_PLANES) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[P521_C4_BYTES_SUM] THEN CONV_TAC NUM_REDUCE_CONV]);;

let P521_C4_XW8_PLANES = prove
 (`!G (l:(num#num)list) e.
     LENGTH l = 16 * G /\ e < 16 * G
     ==> val(p521_c4_xw8 (num_of_bytelist (p521_c4_planes G l)) (16 * G) e) =
         (FST(EL e l) DIV 2 EXP 512) MOD 256 +
         2 EXP 8 * (FST(EL e l) DIV 2 EXP 520) MOD 256`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p521_c4_xw8; P521_C4_VAL_JOINS; VAL_WORD_0; P521_C4_DIV16_MULT] THEN
  ASM_SIMP_TAC[P521_C4_CHUNK_PLANES_TOP] THEN ARITH_TAC);;

let P521_C4_SPLIT528 = prove
 (`!x. x < 2 EXP 528
       ==> (x DIV 2 EXP (128 * 0)) MOD 2 EXP 128 +
           2 EXP 128 * (x DIV 2 EXP (128 * 1)) MOD 2 EXP 128 +
           2 EXP 256 * (x DIV 2 EXP (128 * 2)) MOD 2 EXP 128 +
           2 EXP 384 * (x DIV 2 EXP (128 * 3)) MOD 2 EXP 128 +
           2 EXP 512 * ((x DIV 2 EXP 512) MOD 256 +
                        2 EXP 8 * (x DIV 2 EXP 520) MOD 256) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 128`; `2 EXP 400`] MOD_MULT_MOD) THEN
  MP_TAC(SPECL [`x DIV 2 EXP 128`; `2 EXP 128`; `2 EXP 272`] MOD_MULT_MOD) THEN
  MP_TAC(SPECL [`x DIV 2 EXP 256`; `2 EXP 128`; `2 EXP 144`] MOD_MULT_MOD) THEN
  MP_TAC(SPECL [`x DIV 2 EXP 384`; `2 EXP 128`; `2 EXP 16`] MOD_MULT_MOD) THEN
  MP_TAC(SPECL [`x DIV 2 EXP 512`; `2 EXP 8`; `2 EXP 8`] MOD_MULT_MOD) THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; MULT_CLAUSES; EXP; DIV_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MOD_LT
    (CONV_RULE NUM_REDUCE_CONV th)]) THEN
  W(fun (asl,w) ->
    let ts = setify(find_terms (fun t -> is_binop `(MOD):num->num->num` t) w) in
    MAP_EVERY (fun (k,t) -> SPEC_TAC(t, mk_var("a"^string_of_int k,`:num`)))
              (zip (0--(length ts - 1)) ts)) THEN
  REPEAT GEN_TAC THEN ARITH_TAC);;

let P521_C4_LX_PLANES = prove
 (`!G (l:(num#num)list) e.
     LENGTH l = 16 * G /\ e < 16 * G /\ FST(EL e l) < 2 EXP 528
     ==> p521_c4_lx (num_of_bytelist (p521_c4_planes G l)) (16 * G) e =
         FST(EL e l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_c4_lx] THEN
  ASM_SIMP_TAC[P521_C4_XBLK_PLANES; P521_C4_XW8_PLANES; ARITH_RULE `0 < 4 /\ 1 < 4 /\ 2 < 4 /\ 3 < 4`] THEN
  ASM_SIMP_TAC[P521_C4_SPLIT528]);;

let P521_C4_YBLK_SUM = prove
 (`!t N e n k. val(p521_c4_yblk t N e n k) =
     nsum(0..15) (\i. 2 EXP (8 * i) *
       val(word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + i) +
                                      32 * (e DIV 16) + 16 + e MOD 16)) n:byte))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_c4_yblk; P521_C4_VAL_JOINS] THEN
  W(fun (asl,w) ->
    let f = mk_abs(`i:num`,
      mk_comb(`val:byte->num`,
       subst [`i:num`,`ii:num`]
        `word_xor (p521_c4_chunk t (64 * (N DIV 16) + 32 * (N DIV 16) * (16 * k + ii) +
                          32 * (e DIV 16) + 16 + e MOD 16)) n:byte`)) in
    MP_TAC(BETA_RULE(SPEC f P521_C4_JOIN16_SUM))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let P521_C4_VAL_XOR255 = prove
 (`!c:byte. val(word_xor c (word 255)) = 255 - val c`,
  GEN_TAC THEN REWRITE_TAC[WORD_BLAST `word_xor (c:byte) (word 255) = word_not c`] THEN
  REWRITE_TAC[VAL_WORD_NOT; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_C4_COMPL16_SUM = prove
 (`!f. (!i. i <= 15 ==> f i <= 255)
       ==> nsum(0..15) (\i. 2 EXP (8 * i) * (255 - f i)) =
           (2 EXP 128 - 1) - nsum(0..15) (\i. 2 EXP (8 * i) * f i)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `a + b = c ==> a = c - b`) THEN
  REWRITE_TAC[GSYM NSUM_ADD_NUMSEG; GSYM LEFT_ADD_DISTRIB] THEN
  TRANS_TAC EQ_TRANS `nsum(0..15) (\i. 2 EXP (8 * i) * 255)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV]);;

let P521_C4_VAL_XOR1 = prove
 (`!c:byte. val c <= 1 ==> val(word_xor c (word 1)) = 1 - val c`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `c:byte = word 0 \/ c = word 1` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV));
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV))]);;

let P521_C4_YBLK_BYTES = prove
 (`!G (l:(num#num)list) e k.
     LENGTH l = 16 * G /\ e < 16 * G /\ k < 4
     ==> nsum(0..15) (\i. 2 EXP (8 * i) *
           val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l))
                (64 * G + 32 * G * (16 * k + i) + 32 * (e DIV 16) + 16 + e MOD 16):byte)) =
         (SND(EL e l) DIV 2 EXP (128 * k)) MOD 2 EXP 128 /\
         (!i. i <= 15
              ==> val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l))
                   (64 * G + 32 * G * (16 * k + i) + 32 * (e DIV 16) + 16 + e MOD 16):byte)
                  <= 255)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= 15
        ==> val(p521_c4_chunk (num_of_bytelist (p521_c4_planes G l))
             (64 * G + 32 * G * (16 * k + i) + 32 * (e DIV 16) + 16 + e MOD 16):byte) =
            ((SND(EL e l) DIV 2 EXP (128 * k) DIV 2 EXP (8 * i)) MOD 256)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`G:num`; `l:(num#num)list`; `16 * k + i`; `e:num`]
                 P521_C4_CHUNK_PLANES) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `nsum(0..15) (\i. ((SND(EL e (l:(num#num)list)) DIV 2 EXP (128 * k) DIV
                         2 EXP (8 * i)) MOD 256) * 2 EXP (8 * i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[P521_C4_BYTES_SUM] THEN CONV_TAC NUM_REDUCE_CONV];
    ASM_SIMP_TAC[P521_C4_MOD256_LE]]);;

let P521_C4_YBLK_PLANES = prove
 (`!G (l:(num#num)list) e k.
     LENGTH l = 16 * G /\ e < 16 * G /\ k < 4
     ==> val(p521_c4_yblk (num_of_bytelist (p521_c4_planes G l)) (16 * G) e
               (word 0) k) =
         (SND(EL e l) DIV 2 EXP (128 * k)) MOD 2 EXP 128 /\
         val(p521_c4_yblk (num_of_bytelist (p521_c4_planes G l)) (16 * G) e
               (word 255) k) =
         (2 EXP 128 - 1) - (SND(EL e l) DIV 2 EXP (128 * k)) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P521_C4_YBLK_BYTES) THEN
  REWRITE_TAC[P521_C4_YBLK_SUM; P521_C4_DIV16_MULT; WORD_XOR_0; P521_C4_VAL_XOR255] THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
     let tm = lhand w in
     let f = rand(rand(body(rand tm))) in
     MP_TAC(SPEC (mk_abs(`i:num`, f)) P521_C4_COMPL16_SUM)) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

let P521_C4_YW8_PLANES = prove
 (`!G (l:(num#num)list) e.
     LENGTH l = 16 * G /\ e < 16 * G /\ SND(EL e l) < 2 EXP 521
     ==> val(p521_c4_yw8 (num_of_bytelist (p521_c4_planes G l)) (16 * G) e (word 0)) =
         (SND(EL e l) DIV 2 EXP 512) MOD 256 +
         2 EXP 8 * (SND(EL e l) DIV 2 EXP 520) MOD 256 /\
         val(p521_c4_yw8 (num_of_bytelist (p521_c4_planes G l)) (16 * G) e (word 255)) =
         (255 - (SND(EL e l) DIV 2 EXP 512) MOD 256) +
         2 EXP 8 * (1 - (SND(EL e l) DIV 2 EXP 520) MOD 256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(SND(EL e (l:(num#num)list)) DIV 2 EXP 520) MOD 256 <= 1` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x < 2 ==> x <= 1`) THEN
    MATCH_MP_TAC(ARITH_RULE `x MOD 256 <= x /\ x < 2 ==> x MOD 256 < 2`) THEN
    REWRITE_TAC[MOD_LE] THEN ASM_SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `SND(EL e (l:(num#num)list)) < 2 EXP 521` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p521_c4_yw8; P521_C4_VAL_JOINS; VAL_WORD_0; P521_C4_DIV16_MULT] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_XOR_0; P521_C4_VAL_XOR255] THEN
  ASM_SIMP_TAC[P521_C4_CHUNK_PLANES_TOP] THEN
  ASM_SIMP_TAC[P521_C4_VAL_XOR1; P521_C4_CHUNK_PLANES_TOP] THEN ARITH_TAC);;

let P521_C4_LY_PLANES = prove
 (`!G (l:(num#num)list) e.
     LENGTH l = 16 * G /\ e < 16 * G /\ SND(EL e l) < 2 EXP 521
     ==> p521_c4_ly (num_of_bytelist (p521_c4_planes G l)) (16 * G) e (word 0) =
         SND(EL e l) /\
         p521_c4_ly (num_of_bytelist (p521_c4_planes G l)) (16 * G) e (word 255) =
         2 EXP 521 - 1 - SND(EL e l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p521_c4_ly] THEN
  ASM_SIMP_TAC[P521_C4_YBLK_PLANES; P521_C4_YW8_PLANES;
               ARITH_RULE `0 < 4 /\ 1 < 4 /\ 2 < 4 /\ 3 < 4`] THEN
  MP_TAC(SPEC `SND(EL e (l:(num#num)list))` P521_C4_SPLIT528) THEN
  ANTS_TAC THENL
   [TRANS_TAC LTE_TRANS `2 EXP 521` THEN ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(SND(EL e (l:(num#num)list)) DIV 2 EXP 520) MOD 256 <= 1` MP_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x < 2 ==> x <= 1`) THEN
    MATCH_MP_TAC(ARITH_RULE `x MOD 256 <= x /\ x < 2 ==> x MOD 256 < 2`) THEN
    REWRITE_TAC[MOD_LE] THEN ASM_SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    UNDISCH_TAC `SND(EL e (l:(num#num)list)) < 2 EXP 521` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(SND(EL e (l:(num#num)list)) DIV 2 EXP (128 * 0))`; `2 EXP 128`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`(SND(EL e (l:(num#num)list)) DIV 2 EXP (128 * 1))`; `2 EXP 128`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`(SND(EL e (l:(num#num)list)) DIV 2 EXP (128 * 2))`; `2 EXP 128`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`(SND(EL e (l:(num#num)list)) DIV 2 EXP (128 * 3))`; `2 EXP 128`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`(SND(EL e (l:(num#num)list)) DIV 2 EXP 512)`; `256`] MOD_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  W(fun (asl,w) ->
    let ts = setify(find_terms (fun t -> is_binop `(MOD):num->num->num` t) w) in
    MAP_EVERY (fun (k,t) -> SPEC_TAC(t, mk_var("a"^string_of_int k,`:num`)))
              (zip (0--(length ts - 1)) ts)) THEN
  SPEC_TAC(`SND(EL e (l:(num#num)list))`,`y:num`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT GEN_TAC THEN ARITH_TAC);;

(* The lanes of the four tables in terms of p521_comb_tab. *)

let c4_table_lanes_goal (g,k,n) =
  subst [mk_small_numeral g,`g:num`; mk_small_numeral k,`k:num`; mk_small_numeral n,`n:num`]
  `!e. e < n
       ==> p521_c4_lx (num_of_bytelist (p521_c4_planes g (SUB_LIST(k,n) p521_comb_tab))) n e =
           FST(EL (k + e) p521_comb_tab) /\
           p521_c4_ly (num_of_bytelist (p521_c4_planes g (SUB_LIST(k,n) p521_comb_tab))) n e (word 0) =
           SND(EL (k + e) p521_comb_tab) /\
           p521_c4_ly (num_of_bytelist (p521_c4_planes g (SUB_LIST(k,n) p521_comb_tab))) n e (word 255) =
           p_521 - SND(EL (k + e) p521_comb_tab)`;;

let P521_C4_P521_BOUNDS = prove
 (`!x. x < p_521 ==> x < 2 EXP 521 /\ x < 2 EXP 528`,
  REWRITE_TAC[p_521] THEN ARITH_TAC);;
let P521_C4_P521_EQ = prove
 (`!y. 2 EXP 521 - 1 - y = p_521 - y`, REWRITE_TAC[p_521] THEN ARITH_TAC);;
let P521_C4_TABLE_LANES (g,k,n) =
  let gn = mk_small_numeral g and kn = mk_small_numeral k and nn = mk_small_numeral n in
  let lt = subst [kn,`k:num`; nn,`n:num`] `SUB_LIST(k,n) p521_comb_tab` in
  let gm = ARITH_RULE(mk_eq(mk_binop `( * ):num->num->num` `16` gn, nn)) in
  prove(c4_table_lanes_goal (g,k,n),
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:(num#num)list->num`, lt),
                      mk_binop `( * ):num->num->num` `16` gn)) ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST; P521_COMB_TAB_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`EL:num->(num#num)list->num#num`, `e:num`), lt),
                      mk_comb(mk_comb(`EL:num->(num#num)list->num#num`,
                              mk_binop `(+):num->num->num` kn `e:num`), `p521_comb_tab`)))
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_C4_EL_SUB_LIST THEN REWRITE_TAC[P521_COMB_TAB_LENGTH] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC (mk_binop `(+):num->num->num` kn `e:num`) P521_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [gn; lt; `e:num`] P521_C4_LX_PLANES) THEN
  MP_TAC(SPECL [gn; lt; `e:num`] P521_C4_LY_PLANES) THEN
  ASM_REWRITE_TAC[gm; P521_C4_P521_EQ] THEN
  ASM_SIMP_TAC[P521_C4_P521_BOUNDS]);;
let P521_C4_TABLE_LANES_0 = time P521_C4_TABLE_LANES (8,0,128);;
let P521_C4_TABLE_LANES_1 = time P521_C4_TABLE_LANES (8,128,128);;
let P521_C4_TABLE_LANES_2 = time P521_C4_TABLE_LANES (8,256,128);;
let P521_C4_TABLE_LANES_3 = time P521_C4_TABLE_LANES (16,384,256);;
let P521_C4_IDX_LT256 = prove
 (`!n j m. m < 4 ==> p521_comb_idx n j m < 2 EXP (p521_comb_teeth m - 1) /\
                     2 EXP (p521_comb_teeth m - 1) <= 256`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P521_COMB_IDX_BOUND] THEN
  FIRST_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o MATCH_MP P521_COMB_TEETH_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_C4_LANE_TAB (m,th) =
  (* |- !n j. lx T N (val(word(idx n j m):byte)) = ent_x n j m /\
             ly T N (val(word(idx n j m):byte)) (word(if neg n j m then 255 else 0)) = ent_y n j m *)
  let mn = mk_small_numeral m in
  let lx = lhand(lhand(snd(dest_imp(snd(dest_forall(concl th)))))) in
  let tt = rand(rator(rator lx)) and nt = rand(rator lx) in
  let goal = subst [mn,`m:num`; tt,`t:num`; nt,`N:num`]
   `!n j. p521_c4_lx t N (val(word(p521_comb_idx n j m):byte)) = p521_comb_ent_x n j m /\
          p521_c4_ly t N (val(word(p521_comb_idx n j m):byte))
                         (word(if p521_comb_neg n j m then 255 else 0)) =
          p521_comb_ent_y n j m` in
  prove(goal,
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`n:num`; `j:num`; mn] P521_C4_IDX_LT256) THEN
    REWRITE_TAC[p521_comb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    SUBGOAL_THEN (subst [mn,`m:num`] `val(word(p521_comb_idx n j m):byte) = p521_comb_idx n j m`)
    SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC (subst [mn,`m:num`] `p521_comb_idx n j m`) th) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    REWRITE_TAC[p521_comb_ent_x; p521_comb_ent_y] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN REWRITE_TAC[ADD_CLAUSES] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let P521_C4_LANE_TAB_0 = P521_C4_LANE_TAB (0,P521_C4_TABLE_LANES_0);;
let P521_C4_LANE_TAB_1 = P521_C4_LANE_TAB (1,P521_C4_TABLE_LANES_1);;
let P521_C4_LANE_TAB_2 = P521_C4_LANE_TAB (2,P521_C4_TABLE_LANES_2);;
let P521_C4_LANE_TAB_3 = P521_C4_LANE_TAB (3,P521_C4_TABLE_LANES_3);;

let c4_consts_num =
  rhs(concl((REWRITE_CONV[num_of_bytelist] THENC DEPTH_CONV WORD_NUM_RED_CONV THENC
             NUM_REDUCE_CONV) (mk_comb(`num_of_bytelist`, c4_table_consts_tm))));;
let c4_pass_cst_num =
  let g = concl C4_PASS128 in
  let t = find_term (fun t -> is_eq t && can (term_match [] `read (memory :> bytes(cst:int64,416)) s`) (lhs t)) g in
  rhs t;;
if c4_consts_num <> c4_pass_cst_num
then failwith "c4_consts_num" else ();;
let c4_table_reads_tm =
  let addr k = if k = 0 then `word tables:int64`
               else mk_comb(mk_comb(`word_add:int64->int64->int64`, `word tables:int64`),
                            mk_comb(`word:num->int64`, mk_small_numeral k)) in
  let rd k len v = subst [addr k,`a:int64`; mk_small_numeral len,`l:num`; v,`v:num`]
    `read (memory :> bytes(a,l)) s = v` in
  list_mk_conj
   (map2 (fun (k,len) p -> rd k len (mk_comb(`num_of_bytelist`, p)))
      [0,16896; 16896,16896; 33792,16896; 50688,33792] c4_table_planes_tms @
    [rd 84480 416 c4_consts_num]);;

let P521_JSCALARMULBASE_TABLE_READS = time prove
 (mk_forall(`s:x86state`, mk_forall(`tables:num`,
   mk_imp(`bytes_loaded s (word tables) p521_jscalarmulbase_table_data`,
          c4_table_reads_tm))),
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[P521_JSCALARMULBASE_TABLE_SPLIT] THEN
  REWRITE_TAC[bytes_loaded_append] THEN
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  SUBGOAL_THEN
   `LENGTH(p521_c4_planes 8 (SUB_LIST(0,128) p521_comb_tab)) = 16896 /\
    LENGTH(p521_c4_planes 8 (SUB_LIST(128,128) p521_comb_tab)) = 16896 /\
    LENGTH(p521_c4_planes 8 (SUB_LIST(256,128) p521_comb_tab)) = 16896 /\
    LENGTH(p521_c4_planes 16 (SUB_LIST(384,256) p521_comb_tab)) = 33792`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN
    W(fun (asl,w) -> let p = rand(lhand w) in
       MP_TAC(SPECL [rand(rator p); rand p] P521_C4_LENGTH_PLANES)) THEN
    REWRITE_TAC[LENGTH_SUB_LIST; P521_COMB_TAB_LENGTH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[num_of_bytelist] THENC
     DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main code.                                             *)
(* ------------------------------------------------------------------------- *)

(* The representation of the result, as in the previous proof: a Jacobian
   triple (x,y,z) of field elements, decoded modulo p_521. *)

let represents_p521 = new_definition
 `represents_p521 P (x,y,z) <=>
        x < p_521 /\ y < p_521 /\ z < p_521 /\
        weierstrass_of_jacobian (integer_mod_ring p_521)
         (tripled (modular_decode (576,p_521)) (x,y,z)) = P`;;

(* Lemmas for the final halving and conditional negation of the result. *)

let P521_C4_SHL8_SMALL = prove
 (`!x. x < 2 ==> (2 EXP 8 * x) MOD 2 EXP 64 = 256 * x`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 8 = 256`] THEN
  MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `x < 2` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_C4_BIGNUM_MOD2 = prove
 (`!(h:int64) t. bignum_of_wordlist (CONS h t) MOD 2 = val h MOD 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  SUBGOAL_THEN `val(h:int64) + 2 EXP 64 * bignum_of_wordlist t =
                (2 EXP 63 * bignum_of_wordlist t) * 2 + val h` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(a * b) * 2 = (2 * a) * b`; GSYM(CONJUNCT2 EXP)] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]]);;

let P521_C4_ROT9 = prove
 (`!n0 n1 n2 n3 n4 n5 n6 n7 n8:int64.
     bignum_of_wordlist [n0; n1; n2; n3; n4; n5; n6; n7; n8] < 2 EXP 521
     ==> bignum_of_wordlist
          [word_subword (word_join n1 n0:int128) (1,64);
           word_subword (word_join n2 n1:int128) (1,64);
           word_subword (word_join n3 n2:int128) (1,64);
           word_subword (word_join n4 n3:int128) (1,64);
           word_subword (word_join n5 n4:int128) (1,64);
           word_subword (word_join n6 n5:int128) (1,64);
           word_subword (word_join n7 n6:int128) (1,64);
           word_subword (word_join n8 n7:int128) (1,64);
           word_or (word_ushr n8 1)
                   (word_zx (word_and (word_zx (word_shl n0 8):int32) (word 256)))] =
         bignum_of_wordlist [n0; n1; n2; n3; n4; n5; n6; n7; n8] DIV 2 +
         (bignum_of_wordlist [n0; n1; n2; n3; n4; n5; n6; n7; n8] MOD 2) * 2 EXP 520`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(n8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `x < 2 EXP 521 ==> x DIV 2 EXP 512 < 2 EXP 9`)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_zx (word_and (word_zx (word_shl n0 8):int32) (word 256)):int64 =
    word_shl (word_and n0 (word 1)) 8` SUBST1_TAC THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_or (word_ushr n8 1) (word_shl (word_and n0 (word 1)) 8):int64) =
    val(word_ushr n8 1:int64) + 256 * val n0 MOD 2`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_USHR; BIT_WORD_SHL;
                  BIT_WORD_0; DIMINDEX_64; BIT_WORD_1] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `i = 8` THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BIT_VAL] THEN
        ASM_SIMP_TAC[DIV_LT] THEN CONV_TAC NUM_REDUCE_CONV;
        SUBGOAL_THEN `~(i - 8 = 0) \/ ~(8 <= i)` MP_TAC THENL
         [ASM_ARITH_TAC; CONV_TAC TAUT]];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[VAL_WORD_SHL; WORD_AND_1_BITVAL; VAL_WORD_BITVAL; DIMINDEX_64] THEN
      REWRITE_TAC[BIT_LSB; BITVAL_ODD] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC P521_C4_SHL8_SMALL THEN
      REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join n1 n0:int128) (1,64);
      word_subword (word_join n2 n1:int128) (1,64);
      word_subword (word_join n3 n2:int128) (1,64);
      word_subword (word_join n4 n3:int128) (1,64);
      word_subword (word_join n5 n4:int128) (1,64);
      word_subword (word_join n6 n5:int128) (1,64);
      word_subword (word_join n7 n6:int128) (1,64);
      word_subword (word_join n8 n7:int128) (1,64);
      word_ushr n8 1] =
    bignum_of_wordlist [n0; n1; n2; n3; n4; n5; n6; n7; n8] DIV 2`
  MP_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(n0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[P521_C4_BIGNUM_MOD2] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let P521_C4_HALF_ROT = prove
 (`!N. N < p_521
       ==> p521_comb_half (&N) = &(N DIV 2 + N MOD 2 * 2 EXP 520)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&N:int` P521_COMB_HALF_CONG) THEN
  SPEC_TAC(`p521_comb_half (&N)`,`a:int`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `N DIV 2 + N MOD 2 * 2 EXP 520 < p_521 /\
                2 * (N DIV 2 + N MOD 2 * 2 EXP 520) = N + N MOD 2 * p_521`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`; `2`] DIVISION) THEN
    MP_TAC(SPECL [`N:num`; `2`] MOD_LT_EQ) THEN
    UNDISCH_TAC `N < p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `H = N DIV 2 + N MOD 2 * 2 EXP 520` THEN
  ABBREV_TAC `k = N MOD 2` THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_521:int` THEN CONJ_TAC THENL
   [UNDISCH_TAC `&0:int <= a` THEN UNDISCH_TAC `a:int < &p_521` THEN
    UNDISCH_TAC `H < p_521` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC P521_COMB_CANCEL THEN EXISTS_TAC `&2:int` THEN
  REWRITE_TAC[P521_COMB_TWO_NZ] THEN
  UNDISCH_TAC `(&2 * a == &N) (mod &p_521)` THEN
  UNDISCH_TAC `2 * H = N + k * p_521` THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  SPEC_TAC(`&H:int`,`hh:int`) THEN SPEC_TAC(`&N:int`,`nn:int`) THEN
  SPEC_TAC(`&k:int`,`kk:int`) THEN SPEC_TAC(`&p_521:int`,`pp:int`) THEN
  CONV_TAC INTEGER_RULE);;

let P521_C4_XOR511 = prove
 (`!x:int64. val x < 512 ==> val(word_xor x (word 511)) + val x = 511`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_xor x (word 511):int64 = word_and (word_not x) (word 511)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_XOR; BIT_WORD_AND; BIT_WORD_NOT;
                DIMINDEX_64] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[ARITH_RULE `511 = 2 EXP 9 - 1`; GSYM WORD_OF_BITS_MASK; BIT_WORD_OF_BITS; IN_ELIM_THM; DIMINDEX_64] THEN
    ASM_CASES_TAC `i < 9` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[BIT_VAL] THEN
    SUBGOAL_THEN `val(x:int64) DIV 2 EXP i = 0` (fun th -> REWRITE_TAC[th; ODD]) THEN
    SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    TRANS_TAC LTE_TRANS `512` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `2 EXP 9` THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
  REWRITE_TAC[VAL_WORD_NOT; DIMINDEX_64] THEN
  UNDISCH_TAC `val(x:int64) < 512` THEN SPEC_TAC(`val(x:int64)`,`k:num`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `18446744073709551615 - k = 512 * 36028797018963967 + (511 - k)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE `k < 512 ==> 511 - k < 512`] THEN
  ASM_ARITH_TAC);;
let P521_C4_XOR_MASK9 = prove
 (`!h0 h1 h2 h3 h4 h5 h6 h7 h8:int64 c.
     bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] < 2 EXP 521
     ==> bignum_of_wordlist
          [word_xor h0 (if c then word 18446744073709551615 else word 0);
           word_xor h1 (if c then word 18446744073709551615 else word 0);
           word_xor h2 (if c then word 18446744073709551615 else word 0);
           word_xor h3 (if c then word 18446744073709551615 else word 0);
           word_xor h4 (if c then word 18446744073709551615 else word 0);
           word_xor h5 (if c then word 18446744073709551615 else word 0);
           word_xor h6 (if c then word 18446744073709551615 else word 0);
           word_xor h7 (if c then word 18446744073709551615 else word 0);
           word_xor h8 (word_zx (word_and (word_zx (if c then word 18446744073709551615
                                                   else word 0:int64):int32) (word 511)))] =
         if c then 2 EXP 521 - 1 - bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8]
         else bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(h8:int64) < 512` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `x < 2 EXP 521 ==> x DIV 2 EXP 512 < 2 EXP 9`)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_XOR_0] THEN
  REWRITE_TAC[WORD_BLAST `word_xor (x:int64) (word 18446744073709551615) = word_not x`] THEN
  MP_TAC(SPEC `h8:int64` P521_C4_XOR511) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `a + b = c /\ b <= c ==> a = c - b`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] < 2 EXP 521` THEN
    ARITH_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_NOT; DIMINDEX_64] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND_64)) [`h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`; `h4:int64`; `h5:int64`; `h6:int64`; `h7:int64`] THEN
  UNDISCH_TAC `val(word_xor h8 (word 511):int64) + val(h8:int64) = 511` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let P521_C4_OR9_EQ0 = prove
 (`!h0 h1 h2 h3 h4 h5 h6 h7 h8:int64.
     word_or (word_or (word_or (word_or (word_or (word_or (word_or (word_or h0 h1) h2) h3) h4) h5) h6) h7) h8 = word 0 <=>
     bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] = 0`,
  REWRITE_TAC[WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL; CONJ_ACI]);;

let P521_C4_FINAL_MASK = prove
 (`!b f. word_and (word_neg (word (bitval b))) (word_not (if f then word 18446744073709551615 else word 0)):int64 =
         if b /\ ~f then word 18446744073709551615 else word 0`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN BOOL_CASES_TAC `f:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV);;

let P521_C4_LAST_BOUNDS = prove
 (`!xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 x N z.
     p521_comb_last xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 = (&x,&N,&z)
     ==> x < p_521 /\ N < p_521 /\ z < p_521`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`xS:int`; `nS:int`; `fS:int`; `l0:int`; `l1:int`; `x0:int`; `y0:int`;
                `x1:int`; `y1:int`; `x2:int`; `y2:int`; `x3:int`; `y3:int`] P521_COMB_LAST_NUM) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN
  ASM_MESON_TAC[]);;

(* The correctness of the main code (core, from the pushes to the exit). *)

let C4_SCALAR' = REWRITE_RULE[C_ARGUMENTS; BIGNUM_FROM_MEMORY_BYTES] C4_SCALAR;;

(* Drop the facts about old states only. *)

let C4_CLEAN_TAC =
  let sty = `:x86state` in
  let s0 = mk_var("s0",sty) in
  let stnum v =
    match v with
      Var(nm,ty) when ty = sty && String.length nm > 1 && String.get nm 0 = 's' ->
        (try int_of_string(String.sub nm 1 (String.length nm - 1))
         with Failure _ -> -1)
    | _ -> -1 in
  let is_st v = type_of v = sty in
  W(fun (asl,w) ->
    let k = itlist max (map stnum (frees w)) (-1) in
    let cur = mk_var("s"^string_of_int k,sty) in
    DISCARD_ASSUMPTIONS_TAC (fun th ->
      let fv = frees(concl th) in
      not(mem cur fv) && exists (fun v -> is_st v && v <> s0) fv));;

(* The calls of the routines in the blob at offset 2616 of the trimmed code. *)

let C4_MAIN_BLOB_CALL_TAC th args n =
  X86_SUBROUTINE_SIM_TAC
   (SPECL [`pc:num`; `tables:num`] p521_jscalarmulbase_tmc,
    P521_JSCALARMULBASE_EXEC, 2616, p521_jscalarmulbase_routines_mc, th) args n;;

(* The lookups. *)

let c4_pass_args t ctlw negw =
  [`pc + 2616`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`;
   `read RSI s`; t; `read RDX s`; ctlw; `read RCX s`; negw; `read RDI s`;
   `read RAX s`];;

let c4_tab_terms =
  [`num_of_bytelist (p521_c4_planes 8 (SUB_LIST (0,128) p521_comb_tab))`;
   `num_of_bytelist (p521_c4_planes 8 (SUB_LIST (128,128) p521_comb_tab))`;
   `num_of_bytelist (p521_c4_planes 8 (SUB_LIST (256,128) p521_comb_tab))`;
   `num_of_bytelist (p521_c4_planes 16 (SUB_LIST (384,256) p521_comb_tab))`];;

let c4_ctlv ofs =
  if ofs = 0 then `p521_c4_vec (\j. p521_c4_ctlbyte n j)`
  else subst [mk_small_numeral ofs,`ofsv:num`]
        `p521_c4_vec (\j. p521_c4_ctlbyte n (ofsv + j))`;;

let c4_negv ofs =
  if ofs = 0 then `p521_c4_vec (\j. p521_c4_negbyte n j)`
  else if ofs = 56 then
   `p521_c4_vec (\j. if j < 8 then p521_c4_negbyte n (56 + j)
                     else val(res:int64) DIV 2 EXP (8 * (j - 8)))`
  else subst [mk_small_numeral ofs,`ofsv:num`]
        `p521_c4_vec (\j. p521_c4_negbyte n (ofsv + j))`;;

let C4_VEC_SUBWORD_CONV =
  let pth = SPEC_ALL P521_C4_VEC_SUBWORD in
  let fv = `f:num->num` and cv = `c:num` in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_subword",_),Comb(Const("p521_c4_vec",_),f)),pr)
        when (try let k,l = dest_pair pr in dest_small_numeral l = 8 &&
                  dest_small_numeral k mod 8 = 0 && dest_small_numeral k < 128
              with Failure _ -> false) ->
        let k = dest_small_numeral(fst(dest_pair pr)) in
        let cn = mk_small_numeral (k / 8) in
        let th = INST [f,fv; cn,cv] pth in
        let th1 = MP th (EQT_ELIM(NUM_LT_CONV(lhand(concl th)))) in
        let th2 = CONV_RULE(LAND_CONV(RAND_CONV(LAND_CONV NUM_MULT_CONV))) th1 in
        CONV_RULE(RAND_CONV(RAND_CONV BETA_CONV)) th2
    | _ -> failwith "C4_VEC_SUBWORD_CONV";;

(* Lengths "8 * 9" are normalized to 72, as the simulator does. *)

let C4_72_CONV =
  let t89 = `8 * 9` in
  let th = NUM_MULT_CONV t89 in
  DEPTH_CONV(fun t -> if t = t89 then th else failwith "C4_72_CONV");;

let C4_LANE_TABS =
  [P521_C4_LANE_TAB_0; P521_C4_LANE_TAB_1; P521_C4_LANE_TAB_2; P521_C4_LANE_TAB_3];;

let C4_LANE_RULE th =
  let th1 = CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV C4_VEC_SUBWORD_CONV)) th in
  let th2 = CONV_RULE(RAND_CONV NUM_REDUCE_CONV) th1 in
  let th3 = CONV_RULE(RAND_CONV(REWRITE_CONV[p521_c4_ctlbyte; p521_c4_negbyte])) th2 in
  let th4 = CONV_RULE(RAND_CONV NUM_REDUCE_CONV) th3 in
  let th5 = CONV_RULE(RAND_CONV(REWRITE_CONV C4_LANE_TABS)) th4 in
  CONV_RULE C4_72_CONV th5;;

let C4_PASS_POST_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> try let c = fst(dest_const t) in
                                    c = "p521_c4_lx" || c = "p521_c4_ly"
                                with Failure _ -> false)) (concl th)
    then C4_LANE_RULE th else th);;

let P521_C4_CTLBYTE_LT128 = prove
 (`!n k. 16 <= k ==> p521_c4_ctlbyte n k < 128`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_c4_ctlbyte] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ARITH] THEN
  SUBGOAL_THEN `(k DIV 16 + 3) MOD 4 < 3` ASSUME_TAC THENL
   [SUBGOAL_THEN `k DIV 16 = 1 \/ k DIV 16 = 2 \/ k DIV 16 = 3` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`k:num`; `16`] DIVISION) THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k MOD 16`; `(k DIV 16 + 3) MOD 4`] P521_COMB_IDX_BOUND) THEN
  REWRITE_TAC[p521_comb_teeth] THEN
  SUBGOAL_THEN `~((k DIV 16 + 3) MOD 4 = 3)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let P521_C4_CTL128 = prove
 (`!n ofs. 16 <= ofs
           ==> !c. c < 16
                   ==> val(word_subword (p521_c4_vec (\j. p521_c4_ctlbyte n (ofs + j)))
                                        (8 * c,8):byte) < 128`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P521_C4_VEC_SUBWORD] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MATCH_MP_TAC(ARITH_RULE `x < 128 ==> x MOD 2 EXP 8 < 128`) THEN
  MATCH_MP_TAC P521_C4_CTLBYTE_LT128 THEN ASM_ARITH_TAC);;

let C4_MAIN_PASS_TAC m ofs k =
  let th = if m = 3 then C4_PASS256 else C4_PASS128 in
  (if m = 3 then ALL_TAC else
   ASSUME_TAC(MP (SPECL [`n:num`; mk_small_numeral ofs] P521_C4_CTL128)
                 (ARITH_RULE(mk_binop `(<=):num->num->bool` `16`
                                      (mk_small_numeral ofs))))) THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_EXEC ((k+1)--(k+6)) THEN
  C4_MAIN_BLOB_CALL_TAC th
   (c4_pass_args (el m c4_tab_terms) (c4_ctlv ofs) (c4_negv ofs)) (k+7) THEN
  C4_PASS_POST_TAC THEN C4_CLEAN_TAC;;

(* The columns. *)

let c4_rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`, r),
                      `s:x86state`);;

let c4_col_tail = [`pc + 2616`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let c4_ent j m =
  let jn = mk_small_numeral j and mn = mk_small_numeral m in
  [list_mk_comb(`p521_comb_ent_x`,[`n:num`; jn; mn]);
   list_mk_comb(`p521_comb_ent_y`,[`n:num`; jn; mn])];;

let c4_entx j m =
  list_mk_comb(`p521_comb_ent_x`,[`n:num`; mk_small_numeral j; mk_small_numeral m]);;

let C4_ENT_BOUNDS_TAC j =
  MAP_EVERY (fun m ->
    STRIP_ASSUME_TAC
     (MP (SPECL [`n:num`; mk_small_numeral j; mk_small_numeral m] P521_COMB_ENT_BOUNDS)
         (ARITH_RULE(mk_binop `(<):num->num->bool` (mk_small_numeral m) `4`))))
   (0--3);;

let C4_FRAME_EQ = prove
 (`(MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, (M:x86state->x86state->bool)) =
   (MAYCHANGE [RSP] ,,
    (MAYCHANGE [RIP] ,, MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]) ,, M)`,
  REWRITE_TAC[SOME_FLAGS; MAYCHANGE; SEQ_ASSOC; SEQ_ID]);;

let C4_COL_TH th =
  CONV_RULE C4_72_CONV (REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES; C4_FRAME_EQ] th);;

let C4_COLUMN_TOP' = C4_COL_TH C4_COLUMN_TOP;;
let C4_COLUMN' = C4_COL_TH C4_COLUMN;;
let C4_COLUMN_LAST' = C4_COL_TH C4_COLUMN_LAST;;

let c4_tuple_list =
  let rec go t = try let a,b = dest_pair t in a :: go b with Failure _ -> [t] in go;;

let c4_state_vars k =
  map (fun s -> mk_var(s^"_"^string_of_int k,`:num`)) ["xS"; "nS"; "fS"; "l0"; "l1"];;

let c4_is_app name th =
  let c = concl th in
  is_eq c && (try fst(dest_const(fst(strip_comb(lhs c)))) = name with Failure _ -> false);;

let C4_NAME_STATE_TAC k sth =
  let rs = map rand (c4_tuple_list(rhs(concl sth))) in
  let vs = c4_state_vars k in
  MAP_EVERY (fun (v,r) -> ABBREV_TAC(mk_eq(v,r))) (zip vs rs) THEN
  (fun (asl,w) ->
     let eqs = map (fun r -> snd(find (fun (_,th) ->
                 is_eq(concl th) && lhs(concl th) = r) asl)) rs in
     ASSUME_TAC(REWRITE_RULE eqs sth) (asl,w)) THEN
  SUBGOAL_THEN
   (list_mk_conj(map (fun v -> mk_binop `(<):num->num->bool` v `p_521`) vs))
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; mk_small_numeral k] P521_COMB_ST_NUM) THEN
    ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let C4_TOP_STATE_TAC =
  FIRST_X_ASSUM(fun b0 ->
    if c4_is_app "p521_comb_begin" b0 then
      C4_NAME_STATE_TAC 0 (TRANS (SPEC `n:num` P521_COMB_ST_0_EQ) b0)
    else NO_TAC);;

let C4_COL_STATE_TAC k =
  FIRST_ASSUM(fun sth ->
    if is_eq(concl sth) &&
       lhs(concl sth) = list_mk_comb(`p521_comb_st`,[`n:num`; mk_small_numeral (k-1)])
    then
      let cth = CONV_RULE(RAND_CONV(DEPTH_CONV NUM_SUB_CONV) THENC
                          LAND_CONV(RAND_CONV NUM_SUC_CONV))
                 (MATCH_MP P521_COMB_ST_SUC_EQ sth) in
      FIRST_X_ASSUM(fun c0 ->
        if c4_is_app "p521_comb_col" c0 && lhs(concl c0) = rhs(concl cth)
        then C4_NAME_STATE_TAC k (TRANS cth c0) else NO_TAC)
    else NO_TAC);;

let c4_top_args =
  map c4_rd [`RBP`; `R12`; `R13`; `R14`] @ flat(map (c4_ent 15) (0--3)) @
  map (c4_entx 14) (0--3) @ c4_col_tail;;

let c4_col_args k =
  map c4_rd [`RBP`; `R12`; `R13`; `R14`] @ c4_state_vars k @
  flat(map (c4_ent (14 - k)) (0--3)) @ map (c4_entx (13 - k)) (0--3) @ c4_col_tail;;

(* Drop the facts about the entries of column j once it is done. *)

let C4_DROP_ENT_TAC j =
  let jn = mk_small_numeral j in
  let ex = list_mk_comb(`p521_comb_ent_x`,[`n:num`; jn])
  and ey = list_mk_comb(`p521_comb_ent_y`,[`n:num`; jn]) in
  let isent t = is_comb t && (rator t = ex || rator t = ey) in
  let islt t = try fst(dest_const(rator(rator t))) = "<" with Failure _ -> false in
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    let c = concl th in
    (is_eq c && isent(rhs c)) || (islt c && isent(lhand c)));;

let C4_MAIN_COL_TAC k b =
  C4_ENT_BOUNDS_TAC (13 - k) THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_EXEC ((b+1)--(b+5)) THEN
  C4_MAIN_BLOB_CALL_TAC C4_COLUMN' (c4_col_args k) (b+6) THEN
  C4_COL_STATE_TAC (k + 1) THEN C4_CLEAN_TAC THEN C4_DROP_ENT_TAC (14 - k);;

let c4_last_args =
  map c4_rd [`RBP`; `R13`] @ c4_state_vars 14 @ flat(map (c4_ent 0) (0--3)) @
  c4_col_tail;;

let C4_NAME_LAST_TAC =
  FIRST_X_ASSUM(fun lth ->
    if c4_is_app "p521_comb_last" lth then
      let rs = map rand (c4_tuple_list(rhs(concl lth))) in
      let vs = [`xr:num`; `nr:num`; `zr:num`] in
      MAP_EVERY (fun (v,r) -> ABBREV_TAC(mk_eq(v,r))) (zip vs rs) THEN
      (fun (asl,w) ->
        let eqs = map (fun r -> snd(find (fun (_,th) ->
                    is_eq(concl th) && lhs(concl th) = r) asl)) rs in
        ASSUME_TAC(REWRITE_RULE eqs lth) (asl,w))
    else NO_TAC);;

(* The final halving and conditional negation. *)

let C4_72_SYM_CONV =
  let t72 = `72` in
  let th = SYM(NUM_MULT_CONV `8 * 9`) in
  DEPTH_CONV(fun t -> if t = t72 then th else failwith "C4_72_SYM_CONV");;

let c4_nvs = map (fun i -> mk_var("n_"^string_of_int i,`:int64`)) (0--8);;

let c4_hterms =
  map (fun i -> subst [el (i+1) c4_nvs,`a:int64`; el i c4_nvs,`b:int64`]
                 `word_subword (word_join (a:int64) (b:int64):int128) (1,64):int64`) (0--7) @
  [`word_or (word_ushr (n_8:int64) 1)
            (word_zx (word_and (word_zx (word_shl (n_0:int64) 8):int32) (word 256)))`];;

let C4_FINAL_TAC =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && is_var(rhs c) && mem (rhs c) [`xr:num`; `nr:num`; `zr:num`]
    then CONV_RULE(LAND_CONV C4_72_SYM_CONV) th else th) THEN
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int(c4_state_num (asl,w)),`:x86state`) in
    let rd k = subst [mk_small_numeral k,`k:num`; sv,`s:x86state`]
      `read (memory :> bytes (word_add stackpointer (word k),8 * 9)) s` in
    BIGNUM_LDIGITIZE_TAC "x_" (rd 7360) THEN
    BIGNUM_LDIGITIZE_TAC "n_" (rd 7432) THEN
    BIGNUM_LDIGITIZE_TAC "z_" (rd 7504)) THEN
  W(fun (asl,w) ->
    let k = c4_state_num (asl,w) in
    X86_STEPS_TAC P521_JSCALARMULBASE_EXEC ((k+1)--(k+92))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun lth -> if c4_is_app "p521_comb_last" lth
                         then STRIP_ASSUME_TAC(MATCH_MP P521_C4_LAST_BOUNDS lth)
                         else NO_TAC) THEN
  REWRITE_TAC[represents_p521; bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL c4_nvs P521_C4_ROT9) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [TRANS_TAC LTE_TRANS `p_521` THEN ASM_REWRITE_TAC[p_521] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC] THEN
  REWRITE_TAC[P521_C4_OR9_EQ0] THEN ASM_REWRITE_TAC[P521_C4_FINAL_MASK] THEN
  ABBREV_TAC `H = nr DIV 2 + nr MOD 2 * 2 EXP 520` THEN
  MP_TAC(SPECL (c4_hterms @ [`~(H = 0) /\ ~p521_comb_flip n`]) P521_C4_XOR_MASK9) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "H" THEN MP_TAC(ASSUME `nr < p_521`) THEN REWRITE_TAC[p_521] THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC `nr:num` P521_C4_HALF_ROT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `&xS_14:int`; `&nS_14:int`; `&fS_14:int`; `&l0_14:int`;
                `&l1_14:int`; `xr:num`; `nr:num`; `zr:num`; `H:num`]
               P521_COMB_RESULT_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(if ~(H = 0) /\ ~p521_comb_flip n then 2 EXP 521 - 1 - H else H) =
                (if p521_comb_flip n then H else if H = 0 then 0 else p_521 - H)`
  SUBST1_TAC THENL
   [ASM_CASES_TAC `p521_comb_flip n` THEN ASM_CASES_TAC `H = 0` THEN
    ASM_REWRITE_TAC[p_521] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tripled; modular_decode] THEN
  ASM_SIMP_TAC[INT_REM_LT; INT_POS; INT_OF_NUM_LT];;

let P521_JSCALARMULBASE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        riprel32_within_bounds tables (pc + 0x4d0) /\
        ALL (nonoverlapping (stackpointer,7896))
            [(word pc,0x4d3a); (word tables,84896); (res,216);
             (scalar,72)] /\
        ALL (nonoverlapping (res,216)) [(word pc,0x4d3a)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p521_jscalarmulbase_tmc pc tables) /\
                  read RIP s = word(pc + 0x11) /\
                  bytes_loaded s (word tables)
                    p521_jscalarmulbase_table_data /\
                  read RSP s = word_add stackpointer (word 128) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,9) s = n)
             (\s. read RIP s = word (pc + 0xa26) /\
                  represents_p521 (group_pow p521_group G_521 n)
                       (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,216);
                      memory :> bytes(stackpointer,7896)])`,
  MAP_EVERY X_GEN_TAC [`res:int64`; `scalar:int64`; `n:num`; `tables:num`;
                       `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P521_JSCALARMULBASE_TABLE_READS) THEN
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_EXEC C4_SCALAR'
   [`pc:num`; `tables:num`; `stackpointer:int64`; `res:int64`; `scalar:int64`;
    `n:num`] C4_HYP_TAC THEN
  C4_LEMMA_STEP_TAC P521_JSCALARMULBASE_EXEC C4_DIGLOOP
   [`pc:num`; `tables:num`; `stackpointer:int64`; `n:num`; `res:int64`]
   C4_HYP_TAC THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_EXEC [3] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read R15 s3`)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  C4_MAIN_PASS_TAC 3 0 3 THEN C4_MAIN_PASS_TAC 0 24 10 THEN
  C4_MAIN_PASS_TAC 1 40 17 THEN C4_MAIN_PASS_TAC 2 56 24 THEN
  C4_ENT_BOUNDS_TAC 15 THEN C4_ENT_BOUNDS_TAC 14 THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_EXEC (32--37) THEN
  C4_MAIN_BLOB_CALL_TAC C4_COLUMN_TOP' c4_top_args 38 THEN
  C4_TOP_STATE_TAC THEN C4_CLEAN_TAC THEN C4_DROP_ENT_TAC 15 THEN
  MAP_EVERY (fun k -> C4_MAIN_COL_TAC k (38 + 6 * k)) (0--5) THEN
  C4_MAIN_PASS_TAC 0 16 74 THEN C4_MAIN_PASS_TAC 1 32 81 THEN
  C4_MAIN_PASS_TAC 2 48 88 THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_EXEC [96] THEN
  MAP_EVERY (fun k -> C4_MAIN_COL_TAC k (96 + 6 * (k - 6))) (6--13) THEN
  C4_ENT_BOUNDS_TAC 0 THEN
  X86_STEPS_TAC P521_JSCALARMULBASE_EXEC (145--147) THEN
  C4_MAIN_BLOB_CALL_TAC C4_COLUMN_LAST' c4_last_args 148 THEN
  C4_NAME_LAST_TAC THEN C4_CLEAN_TAC THEN C4_DROP_ENT_TAC 0 THEN
  C4_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The subroutine wrappers (the tactics of                                   *)
(* x86/proofs/utils/p521_scalarmulbase_common.ml, renamed). The standard ABI *)
(* subroutine theorems are first                                             *)
(* proved with the precise SIMD frame ZMM0, ..., ZMMk (k = 15), which the    *)
(* Windows wrappers need since they save only xmm6, ..., xmm15, and the     *)
(* usual theorems with MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI follow by  *)
(* frame weakening.                                                          *)
(* ------------------------------------------------------------------------- *)

let p521_c4_simd_frame k =
  let zmms =
    String.concat "; " (map (fun i -> "ZMM"^string_of_int i) (0--k)) in
  let fr = parse_term
   ("MAYCHANGE [RIP] ,,
     MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE [" ^ zmms ^ "] ,,
     MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]") in
  subst [fr,`MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`];;

let P521_C4_FRAME_WEAKEN_TAC th =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP th) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

let P521_C4_FRAME_WEAKEN_SAFE_TAC th =
  MP_TAC th THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

(* The Windows entry saves rdi, rsi and xmm6, ..., xmmk, moves the two       *)
(* arguments, calls the standard entry at offset off (step n1) and restores  *)
(* them (up to step n2).                                                     *)

let P521_C4_WINDOWS_PRESERVE_TAC k =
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

let P521_C4_WINDOWS_EPILOG_TAC k n =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  MAP_EVERY (fun i ->
    ABBREV_TAC(mk_eq(mk_var("ymm"^string_of_int i^"_epilog",`:int256`),
      list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                   [mk_const("YMM"^string_of_int i,[]); sv])))) (6--k);;

let P521_C4_WINDOWS_TAIL_TAC wexec k (n1,n2) =
  P521_C4_WINDOWS_EPILOG_TAC k n1 THEN
  X86_STEPS_TAC wexec ((n1+1)--n2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC;;

let P521_C4_WINDOWS_CORRECT_TAC (wtmc,wexec) (tmc,execth,th) bldth frame
                                (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  P521_C4_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  X86_SUBROUTINE_SIM_TAC (wtmc,wexec,off,tmc,REWRITE_RULE[bldth] th)
    [`read RDI s`; `read RSI s`;
     `read (memory :> bytes (read RSI s,8 * 9)) s`; `tables:num`;
     pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] n1 THEN
  P521_C4_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN CONV_TAC WORD_BLAST;;

let P521_C4_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,execth,th) bldth frame
                             (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[bldth; fst execth] th) "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  P521_C4_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `tables:num`;
       pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`tables:num`; `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  P521_C4_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

(* The standard ABI subroutine theorem, first with the precise SIMD frame
   that the Windows wrapper needs, as it saves only xmm6-xmm15. *)

let p521_jscalarmulbase_noibt_goal =
 `!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 1232) /\
    ALL (nonoverlapping (word_sub stackpointer (word 7944),7944))
        [(word pc,LENGTH (p521_jscalarmulbase_tmc pc tables));
         (word tables,84896); (scalar,72)] /\
    ALL (nonoverlapping (res,216))
        [(word pc,LENGTH (p521_jscalarmulbase_tmc pc tables));
         (word_sub stackpointer (word 7944),7952)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p521_jscalarmulbase_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p521_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,9) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p521 (group_pow p521_group G_521 n)
                   (bignum_triple_from_memory(res,9) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,216);
                     memory :>
                     bytes(word_sub stackpointer (word 7944),7944)])`;;

let P521_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA = time prove
 (p521_c4_simd_frame 15 p521_jscalarmulbase_noibt_goal,
  REWRITE_TAC[P521_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P521_JSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P521_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P521_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P521_JSCALARMULBASE_EXEC]
    P521_JSCALARMULBASE_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 7944);;

let P521_JSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT = time prove
 (p521_jscalarmulbase_noibt_goal,
  P521_C4_FRAME_WEAKEN_TAC P521_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA);;

(* Bridge equation relating the IBT mc to the trimmed mc, for ADD_IBT_RULE
   on these relocatable (pc- and table-parametrized) mcs. *)

let P521_JSCALARMULBASE_MC_BRIDGE = prove
 (`!pc tables. p521_jscalarmulbase_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p521_jscalarmulbase_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p521_jscalarmulbase_mc;
              p521_jscalarmulbase_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &1232:int = &pc + &1236`]);;

let LENGTH_P521_JSCALARMULBASE_MC = prove
 (`!pc tables. LENGTH (p521_jscalarmulbase_mc pc tables) = 0x4d3e`,
  REWRITE_TAC[P521_JSCALARMULBASE_MC_BRIDGE; LENGTH_APPEND; LENGTH;
              fst P521_JSCALARMULBASE_EXEC] THEN ARITH_TAC);;

let P521_JSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 1236) /\
    ALL (nonoverlapping (word_sub stackpointer (word 7944),7944))
        [(word pc,LENGTH (p521_jscalarmulbase_mc pc tables));
         (word tables,84896); (scalar,72)] /\
    ALL (nonoverlapping (res,216))
        [(word pc,LENGTH (p521_jscalarmulbase_mc pc tables));
         (word_sub stackpointer (word 7944),7952)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p521_jscalarmulbase_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p521_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,9) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p521 (group_pow p521_group G_521 n)
                   (bignum_triple_from_memory(res,9) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,216);
                     memory :> bytes(word_sub stackpointer (word 7944),7944)])`,
  REWRITE_TAC[LENGTH_P521_JSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P521_JSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P521_JSCALARMULBASE_EXEC]
      P521_JSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

(* The Windows entry prepends an ABI dispatcher to the standard ABI body:
   it saves rdi, rsi and xmm6-xmm15, calls the standard code and restores
   them. *)

let p521_jscalarmulbase_windows_mc,_ =
  define_assert_relocs_from_elf
    "p521_jscalarmulbase_windows_mc"
    "x86/p521/p521_jscalarmulbase.obj"
    (fun b ADDR -> p521_jscalarmulbase_body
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

let p521_jscalarmulbase_windows_tmc =
  define_trimmed "p521_jscalarmulbase_windows_tmc"
                 p521_jscalarmulbase_windows_mc;;

let WINDOWS_P521_JSCALARMULBASE_EXEC =
  X86_MK_EXEC_RULE p521_jscalarmulbase_windows_tmc;;

let P521_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 1388) /\
    ALL (nonoverlapping (word_sub stackpointer (word 8136),8136))
        [(word pc,LENGTH (p521_jscalarmulbase_windows_tmc pc tables));
         (word tables,84896); (scalar,72)] /\
    ALL (nonoverlapping (res,216))
        [(word pc,LENGTH (p521_jscalarmulbase_windows_tmc pc tables));
         (word_sub stackpointer (word 8136),8144)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p521_jscalarmulbase_windows_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p521_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,9) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p521 (group_pow p521_group G_521 n)
                   (bignum_triple_from_memory(res,9) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,216);
                     memory :>
                     bytes(word_sub stackpointer (word 8136),8136)])`,
  P521_C4_WINDOWS_CORRECT_TAC
   (p521_jscalarmulbase_windows_tmc,
    WINDOWS_P521_JSCALARMULBASE_EXEC)
   (p521_jscalarmulbase_tmc,P521_JSCALARMULBASE_EXEC,
    P521_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA)
   P521_JSCALARMULBASE_BYTES_LOADED_DATA 8136 (15,0x9c,17,31));;

let P521_JSCALARMULBASE_WINDOWS_MC_BRIDGE = prove
 (`!pc tables. p521_jscalarmulbase_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p521_jscalarmulbase_windows_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p521_jscalarmulbase_windows_mc;
              p521_jscalarmulbase_windows_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &1388:int = &pc + &1392`]);;

let LENGTH_P521_JSCALARMULBASE_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH (p521_jscalarmulbase_windows_mc pc tables) = 0x4dda`,
  REWRITE_TAC[P521_JSCALARMULBASE_WINDOWS_MC_BRIDGE; LENGTH_APPEND;
              LENGTH; fst WINDOWS_P521_JSCALARMULBASE_EXEC] THEN
  ARITH_TAC);;

let P521_JSCALARMULBASE_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 1392) /\
    ALL (nonoverlapping (word_sub stackpointer (word 8136),8136))
        [(word pc,LENGTH (p521_jscalarmulbase_windows_mc pc tables));
         (word tables,84896); (scalar,72)] /\
    ALL (nonoverlapping (res,216))
        [(word pc,LENGTH (p521_jscalarmulbase_windows_mc pc tables));
         (word_sub stackpointer (word 8136),8144)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p521_jscalarmulbase_windows_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p521_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,9) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p521 (group_pow p521_group G_521 n)
                   (bignum_triple_from_memory(res,9) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,216);
                     memory :>
                     bytes(word_sub stackpointer (word 8136),8136)])`,
  REWRITE_TAC[LENGTH_P521_JSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P521_JSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P521_JSCALARMULBASE_EXEC]
      P521_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety: the field operations (call forms,        *)
(* sharpened to exclude the SIMD registers as for correctness).              *)
(* ------------------------------------------------------------------------- *)

let C4_SHARP_STACK_SAFE noibtth (tmc,safeth,regs,stk) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_STACK_TAC tmc safeth regs stk THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

let C4_SHARP_NOSTACK_SAFE noibtth (tmc,safeth) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_NOSTACK_TAC tmc safeth THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

let C4_MUL_SAFE_TH = time C4_SHARP_STACK_SAFE BIGNUM_MUL_P521_NOIBT_SUBROUTINE_SAFE
  (bignum_mul_p521_tmc,BIGNUM_MUL_P521_SAFE,`[RBX; RBP; R12; R13; R14; R15]`,112);;
let C4_SQR_SAFE_TH = time C4_SHARP_STACK_SAFE BIGNUM_SQR_P521_NOIBT_SUBROUTINE_SAFE
  (bignum_sqr_p521_tmc,BIGNUM_SQR_P521_SAFE,`[RBP; R12; R13; R14; R15]`,104);;
let C4_ADD_SAFE_TH = time C4_SHARP_STACK_SAFE BIGNUM_ADD_P521_NOIBT_SUBROUTINE_SAFE
  (bignum_add_p521_tmc,BIGNUM_ADD_P521_SAFE,`[RBX; R12]`,16);;
let C4_SUB_SAFE_TH = time C4_SHARP_STACK_SAFE BIGNUM_SUB_P521_NOIBT_SUBROUTINE_SAFE
  (bignum_sub_p521_tmc,BIGNUM_SUB_P521_SAFE,`[RBX; R12]`,16);;
let C4_DBL_SAFE_TH = time C4_SHARP_NOSTACK_SAFE BIGNUM_DOUBLE_P521_NOIBT_SUBROUTINE_SAFE
  (bignum_double_p521_tmc,BIGNUM_DOUBLE_P521_SAFE);;
let C4_MODN_SAFE_TH = time C4_SHARP_NOSTACK_SAFE BIGNUM_MOD_N521_9_NOIBT_SUBROUTINE_SAFE
  (bignum_mod_n521_9_tmc,BIGNUM_MOD_N521_9_SAFE);;

(* The local routines dsub (2 * x - y) and quad (4 * x). *)

let c4_dsub_spec,c4_dsub_pub = mk_safety_spec ~keep_maychanges:true
    (assoc "bignum_sub_p521" subroutine_signatures) C4_DSUB_CORRECT C4_DSUB_EXEC;;

let C4_DSUB_SAFE = time prove
 (c4_dsub_spec,
  PROVE_SAFETY_SPEC_TAC ~public_vars:c4_dsub_pub C4_DSUB_EXEC);;

let c4_quad_spec,c4_quad_pub = mk_safety_spec ~keep_maychanges:true
    (assoc "bignum_double_p521" subroutine_signatures) C4_QUAD_CORRECT C4_QUAD_EXEC;;

let C4_QUAD_SAFE = time prove
 (c4_quad_spec,
  PROVE_SAFETY_SPEC_TAC ~public_vars:c4_quad_pub C4_QUAD_EXEC);;

let C4_DSUB_CALL_SAFE = time prove
 (subst [`c4_dsub_tmc`,`bignum_sub_p521_tmc`]
        (concl BIGNUM_SUB_P521_NOIBT_SUBROUTINE_SAFE),
  X86_PROMOTE_RETURN_STACK_TAC c4_dsub_tmc C4_DSUB_SAFE `[RBX; R12]` 16 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let C4_QUAD_CALL_SAFE = time prove
 (subst [`c4_quad_tmc`,`bignum_double_p521_tmc`]
        (concl BIGNUM_DOUBLE_P521_NOIBT_SUBROUTINE_SAFE),
  X86_PROMOTE_RETURN_NOSTACK_TAC c4_quad_tmc C4_QUAD_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let C4_DSUB_SAFE_TH = time C4_SHARP_STACK_SAFE C4_DSUB_CALL_SAFE
  (c4_dsub_tmc,C4_DSUB_SAFE,`[RBX; R12]`,16);;
let C4_QUAD_SAFE_TH = time C4_SHARP_NOSTACK_SAFE C4_QUAD_CALL_SAFE
  (c4_quad_tmc,C4_QUAD_SAFE);;

(* ------------------------------------------------------------------------- *)
(* Safety of the column routines (calls of the field operations only).      *)
(* ------------------------------------------------------------------------- *)

let C4_SAFE_RUN_TAC =
  let pat = `read RIP s = a` in
  fun exec calls stop ->
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) -> can (term_match [] pat) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = c4_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

let C4_SAFE_CALL_TAC mc exec off subtmc args allowed assump_name n =
  REMOVE_THEN assump_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (mc,exec,off,subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off);
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) n
    THENL [EXISTS_E2_TAC(ref allowed);
           LABEL_TAC assump_name safety_th]);;

let c4_safe_callees =
  let rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                             r),`s:x86state`) in
  let a3 = [rd `RDI`; rd `RSI`; rd `RDX`] and a2 = [rd `RDI`; rd `RSI`] in
  let off nm = assoc nm c4_callee_offs in
  [off "mul",bignum_mul_p521_tmc,C4_MUL_SAFE_TH,"H_MUL_SAFE",a3;
   off "sqr",bignum_sqr_p521_tmc,C4_SQR_SAFE_TH,"H_SQR_SAFE",a2;
   off "add",bignum_add_p521_tmc,C4_ADD_SAFE_TH,"H_ADD_SAFE",a3;
   off "sub",bignum_sub_p521_tmc,C4_SUB_SAFE_TH,"H_SUB_SAFE",a3;
   off "dbl",bignum_double_p521_tmc,C4_DBL_SAFE_TH,"H_DBL_SAFE",a2;
   off "dsub",c4_dsub_tmc,C4_DSUB_SAFE_TH,"H_DSUB_SAFE",a3;
   off "quad",c4_quad_tmc,C4_QUAD_SAFE_TH,"H_QUAD_SAFE",a2];;

(* The safety statement of a routine of the blob from its correctness goal:
   only the pointer arguments argv, pc, stackpointer and returnaddress, the
   nonoverlapping antecedents, the readable and writable regions rd, wr. *)

let c4_safe_of_goal goal argv rd wr =
  let vars,body = strip_forall goal in
  let ant,ens = dest_imp body in
  let is_nonov c =
    can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "nonoverlapping")) c in
  let ants = filter is_nonov (conjuncts ant) in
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
      | _ -> false)) in
  let precs = filter keep (conjuncts prebody) in
  let ev = `e:(uarch_event)list` in
  let pre' = mk_abs(sv,list_mk_conj(precs @
               [mk_eq(mk_comb(`read events`,sv),ev)])) in
  let allv = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`] in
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
  mk_exists(fev,list_mk_forall(ev::allv,
    mk_imp(list_mk_conj ants,ens')));;

(* The readable and writable regions of the column routines. *)

let c4_col_rdwr extra_rd =
  let sp120 = `(word_sub stackpointer (word 120),128):int64#num`
  and sp120w = `(word_sub stackpointer (word 120),120):int64#num`
  and scr = `(word_add stackpointer (word 6216),1384):int64#num` in
  mk_list(extra_rd @ [scr; sp120],`:int64#num`),
  mk_list([scr; sp120w],`:int64#num`);;

(* The column routines, in segments of ten calls (the boundaries are return
   points of calls) by ENSURES_EVENTS_SEQUENCE_TAC, so that each final
   DISCHARGE_SAFETY_PROPERTY_TAC has a short event trace; the invariant at a
   boundary is the stack pointer, the return address and the argument
   registers. The frame is the 120 bytes below the return address (the
   callees' stack) and the scratch area above it. *)

let C4_COL_SAFE_TAC argv regs bounds =
  let mc = p521_jscalarmulbase_routines_mc and exec = P521_JSCALARMULBASE_ROUTINES_EXEC in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let pcoff off = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  let allv = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`] in
  let fty = itlist (fun v t -> mk_fun_ty (type_of v) t) allv
              `:(uarch_event)list` in
  let nseg = length bounds + 1 in
  let segv i = mk_var("f_ev_s"^string_of_int i,fty) in
  let args = argv @ [`pc:num`; `word_sub stackpointer (word 120):int64`;
                     `returnaddress:int64`] in
  let app = `APPEND:(uarch_event)list->(uarch_event)list->(uarch_event)list` in
  let rec build i =
    if i = 1 then list_mk_comb(segv 1,args)
    else mk_comb(mk_comb(app,list_mk_comb(segv i,args)),build (i - 1)) in
  let fev = list_mk_abs(allv,build nseg) in
  let allowed = allv @ map segv (1--nseg) in
  let calls = map (fun (off,tmc,_,nm,cargs) ->
      entry off, C4_SAFE_CALL_TAC mc exec off tmc cargs allowed nm)
    c4_safe_callees in
  let inv =
    let sv = `s:x86state` in
    let rd r = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                            [r; sv]) in
    mk_abs(sv,list_mk_conj
     ([mk_eq(rd `RSP`,`word_add stackpointer (word 120):int64`);
       mk_eq(list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
               [`memory :> bytes64 (word_add stackpointer (word 120))`; sv]),
             `returnaddress:int64`)] @
      map (fun (r,v) -> mk_eq(rd r,v)) regs)) in
  let seg_tac stop =
    ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
    C4_SAFE_RUN_TAC exec calls stop THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC in
  let barr = Array.of_list bounds in
  let rec prefix j =
    if j = 1 then seg_tac (entry barr.(0))
    else ENSURES_EVENTS_SEQUENCE_TAC (pcoff barr.(j - 2)) inv THEN
         CONJ_TAC THENL [prefix (j - 1); seg_tac (entry barr.(j - 1))] in
  MAP_EVERY (fun (_,_,th,nm,_) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm)
    c4_safe_callees THEN
  CONCRETIZE_F_EVENTS_TAC fev THEN
  REPEAT META_EXISTS_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC 120 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_EVENTS_SEQUENCE_TAC (pcoff barr.(nseg - 2)) inv THEN
  CONJ_TAC THENL [prefix (nseg - 1); seg_tac `returnaddress:int64`];;

let c4_col_regs4 =
  [`RBP`,`cur:int64`; `R12`,`nxt:int64`; `R13`,`cur3:int64`; `R14`,`nxt3:int64`];;

let c4_col_regs2 = [`RBP`,`cur:int64`; `R13`,`cur3:int64`];;

let P521_C4_COLUMN_TOP_SAFE = time prove
 (let rd,wr = c4_col_rdwr [`(cur,432):int64#num`; `(nxt,432):int64#num`;
                           `(cur3,144):int64#num`; `(nxt3,144):int64#num`] in
  c4_safe_of_goal c4_start_goal [`cur:int64`; `nxt:int64`; `cur3:int64`; `nxt3:int64`]
    rd wr,
  C4_COL_SAFE_TAC [`cur:int64`; `nxt:int64`; `cur3:int64`; `nxt3:int64`]
    c4_col_regs4 [252; 517; 797; 1071; 1345]);;

let P521_C4_COLUMN_SAFE = time prove
 (let rd,wr = c4_col_rdwr [`(cur,432):int64#num`; `(nxt,432):int64#num`;
                           `(cur3,144):int64#num`; `(nxt3,144):int64#num`] in
  c4_safe_of_goal c4_col_goal [`cur:int64`; `nxt:int64`; `cur3:int64`; `nxt3:int64`]
    rd wr,
  C4_COL_SAFE_TAC [`cur:int64`; `nxt:int64`; `cur3:int64`; `nxt3:int64`]
    c4_col_regs4 [1637; 1901; 2183; 2456; 2730; 3012; 3278]);;

let P521_C4_COLUMN_LAST_SAFE = time prove
 (let rd,wr = c4_col_rdwr [`(cur,432):int64#num`; `(cur3,144):int64#num`] in
  c4_safe_of_goal c4_last_goal [`cur:int64`; `cur3:int64`] rd wr,
  C4_COL_SAFE_TAC [`cur:int64`; `cur3:int64`]
    c4_col_regs2 [3744; 4008; 4290; 4556; 4846; 5120]);;

(* ------------------------------------------------------------------------- *)
(* Safety of the lookup passes: the block loop (4 blocks of 16 byte planes)  *)
(* and the row loop inside it (16 rows) by ENSURES_EVENTS_WHILE_UP2_TAC, the *)
(* invariants keeping only the addresses, the counters and the return        *)
(* address. The values of the vector registers are dropped after each step   *)
(* (no address and no branch depends on them).                               *)
(* ------------------------------------------------------------------------- *)

(* The loop tactics of the safety proofs, for a counter variable v. *)

let C4_LOOP_COND_VTAC v k =
  let kn = mk_small_numeral k in
  let zero = `0` in
  W(fun (asl,w) ->
    let tm = find_term (fun t ->
      is_eq t && rand t = zero &&
      (match lhand t with
         Comb(Const("val",_),Comb(Comb(Const(f,_),_),_)) ->
           f = "word_sub" || f = "word_add"
       | _ -> false)) w in
    let gl = subst [kn,`k:num`; tm,`t:bool`; v,`i:num`]
                   `i < k ==> (t <=> i + 1 = k)` in
    let th = prove(mk_forall(v,gl),
      CONV_TAC EXPAND_CASES_CONV THEN
      CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV) in
    REWRITE_TAC[MP (SPEC v th)
                   (ASSUME(mk_binop `(<):num->num->bool` v kn))] THEN
    ASM_SIMP_TAC[ARITH_RULE(subst [kn,`k:num`; v,`i:num`]
      `i < k ==> (~(i + 1 = k) <=> i + 1 < k)`)]);;

let C4_SAFE_COUNTER_VTAC v k =
  UNDISCH_TAC (mk_binop `(<):num->num->bool` v (mk_small_numeral k)) THEN
  SPEC_TAC(v,v) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let C4_SAFE_BODY_FINISH_VTAC v k =
  REPEAT CONJ_TAC THEN
  FIRST [COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE;
         C4_SAFE_COUNTER_VTAC v k THEN NO_TAC;
         DISCHARGE_SAFETY_PROPERTY_TAC];;

let C4_LOOP_COND_TAC = C4_LOOP_COND_VTAC `i:num`;;
let C4_SAFE_COUNTER_TAC = C4_SAFE_COUNTER_VTAC `i:num`;;
let C4_SAFE_BODY_FINISH_TAC = C4_SAFE_BODY_FINISH_VTAC `i:num`;;

(* Steps dropping the facts about the vector registers. *)

let c4_is_vreg_read =
  let sty = `:x86state` in
  let is_vreg t =
    match t with
      Const(n,_) -> String.length n >= 3 &&
                    (let p = String.sub n 0 3 in p = "ZMM" || p = "YMM" || p = "XMM")
    | _ -> false in
  fun th ->
    let c = concl th in
    is_eq c &&
    (match lhs c with
       Comb(Comb(Const("read",_),r),Var(_,ty)) when ty = sty ->
         can (find_term is_vreg) r
     | _ -> false);;

let C4_SAFE_SIMD_STEPS_TAC exec ns =
  MAP_EVERY (fun n ->
    X86_STEPS_TAC exec [n] THEN DISCARD_ASSUMPTIONS_TAC c4_is_vreg_read) ns;;

let C4_SAFE_SIMD_RUN_TAC =
  let pat = `read RIP s = a` in
  fun exec stop ->
    let ripof (asl,w) =
      let th = snd(find (fun (_,th) -> can (term_match [] pat) (concl th)) asl) in
      rand(concl th) in
    let rec loop (asl,w) =
      let r = ripof (asl,w) in
      if r = stop then ALL_TAC (asl,w) else
      let n = c4_state_num (asl,w) in
      (C4_SAFE_SIMD_STEPS_TAC exec [n+1] THEN loop) (asl,w) in
    loop;;

(* The event traces of a pass: prologue, 4 blocks (block prologue, 16 rows,
   transposition), return. *)

let c4_pass_f_events =
 `\(tab:int64) (ctlp:int64) (negp:int64) (out:int64) (cst:int64) (pc:num)
   (stackpointer:int64) (returnaddress:int64).
    APPEND (f_ev_post tab ctlp negp out cst pc stackpointer returnaddress)
     (APPEND
       (ENUMERATEL 4 (\i.
          APPEND (f_ev_bpost tab ctlp negp out cst pc stackpointer returnaddress i)
           (APPEND
             (ENUMERATEL 16 (\j.
                f_ev_row tab ctlp negp out cst pc stackpointer returnaddress i j))
             (f_ev_bpre tab ctlp negp out cst pc stackpointer returnaddress i))))
       (f_ev_pre tab ctlp negp out cst pc stackpointer returnaddress))
    :(uarch_event)list`;;

let C4_APPEND_REASSOC = METIS[APPEND_ASSOC]
  `(exists e2. P e2 /\
     e2 = APPEND (APPEND (APPEND epil (APPEND loop prol)) tail) tail2 /\
     Q e2)
   <=>
   (exists e2. P e2 /\
     e2 = APPEND (APPEND epil (APPEND loop prol)) (APPEND tail tail2) /\
     Q e2)`;;

(* n = 128 or 256 entries; the offsets in the blob of the entry, the block
   loop, the row loop and the ends of the row and block loops; the numbers
   of instructions of a row and of the block epilogue. *)

let C4_PASS_SAFE_TAC n (entry,blk,row,rowx,blkx) (nrow,nbpost) =
  let exec = P521_JSCALARMULBASE_ROUTINES_EXEC in
  let pcn k = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral k) in
  let pcw k = mk_comb(`word:num->int64`,pcn k) in
  let ins = subst [mk_small_numeral (4 * n),`t0:num`;
                   mk_small_numeral (32 * n),`bst:num`;
                   mk_small_numeral (2 * n),`rst:num`] in
  let block_inv = ins
   `\i s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RSI s = word_add tab (word (t0 + bst * i)) /\
          read RDI s = word_add out (word (16 * i)) /\
          read R11 s = word (16 * i) /\
          read RAX s = cst`
  and row_inv = ins
   `\j s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RSI s = word_add tab (word (t0 + bst * i + rst * j)) /\
          read R9 s = word_add stackpointer (word (6728 + 32 * j)) /\
          read RCX s = word (16 - j) /\
          read RDI s = word_add out (word (16 * i)) /\
          read R11 s = word (16 * i) /\
          read RAX s = cst` in
  let fin = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  CONCRETIZE_F_EVENTS_TAC c4_pass_f_events THEN
  REPEAT META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `tab:int64`; `ctlp:int64`; `negp:int64`;
    `out:int64`; `cst:int64`; `pc:num`; `stackpointer:int64`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `4` (pcn blk) (pcn blkx) block_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** The prologue ***)
    ENSURES_INIT_TAC "s0" THEN
    C4_SAFE_SIMD_RUN_TAC exec (pcw blk) THEN
    fin THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; SUB_0] THEN
    ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** A block ***)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[ENUMERATEL_ADD1] THEN REWRITE_TAC[C4_APPEND_REASSOC] THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `16` (pcn row) (pcn rowx) row_inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      (*** The block prologue ***)
      ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      X86_STEPS_TAC exec (1--2) THEN
      fin THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; SUB_0] THEN
      ASM_REWRITE_TAC[] THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      (*** A row ***)
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      C4_SAFE_SIMD_STEPS_TAC exec (1--nrow) THEN
      fin THEN C4_LOOP_COND_VTAC `j:num` 16 THEN
      C4_SAFE_BODY_FINISH_VTAC `j:num` 16;

      (*** The block epilogue ***)
      ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      C4_SAFE_SIMD_STEPS_TAC exec (1--nbpost) THEN
      fin THEN C4_LOOP_COND_VTAC `i:num` 4 THEN
      C4_SAFE_BODY_FINISH_VTAC `i:num` 4];

    (*** The return ***)
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC exec [1] THEN fin THEN
    DISCHARGE_SAFETY_PROPERTY_TAC];;

let c4_pass_rdwr n nl stride =
  let tabn = mk_small_numeral (132 * n)
  and outn = mk_small_numeral (stride * (nl - 1) + 144) in
  let ins = subst [tabn,`tn:num`; outn,`on:num`] in
  mk_list(map ins [`(tab,tn):int64#num`; `(ctlp,16):int64#num`; `(negp,16):int64#num`;
                   `(cst,416):int64#num`; `(out,on):int64#num`;
                   `(word_add stackpointer (word 6216),1024):int64#num`;
                   `(stackpointer,8):int64#num`],`:int64#num`),
  mk_list(map ins [`(word_add stackpointer (word 6216),1024):int64#num`;
                   `(out,on):int64#num`],`:int64#num`);;

let P521_C4_PASS128_SAFE = time prove
 (let rd,wr = c4_pass_rdwr 128 8 432 in
  c4_safe_of_goal c4_pass128_goal
    [`tab:int64`; `ctlp:int64`; `negp:int64`; `out:int64`; `cst:int64`] rd wr,
  C4_PASS_SAFE_TAC 128 (5366,7103,7116,7272,8195) (31,144));;

let P521_C4_PASS256_SAFE = time prove
 (let rd,wr = c4_pass_rdwr 256 16 144 in
  c4_safe_of_goal c4_pass256_goal
    [`tab:int64`; `ctlp:int64`; `negp:int64`; `out:int64`; `cst:int64`] rd wr,
  C4_PASS_SAFE_TAC 256 (8196,11392,11405,11737,13156) (55,212));;

(* ------------------------------------------------------------------------- *)
(* Safety of the main code: the digit loop by ENSURES_EVENTS_WHILE_UP2_TAC,  *)
(* the calls by the callee safety theorems.                                  *)
(* ------------------------------------------------------------------------- *)

let c4_main_safe_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `f_ev_pre:int64->int64->num->num->int64->(uarch_event)list`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

let C4_MAIN_SAFE_CALL_TAC (off,subtmc) args th_name allowed n =
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (SPECL [`pc:num`; `tables:num`] p521_jscalarmulbase_tmc,
       P521_JSCALARMULBASE_EXEC,off,subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`])
      n THENL
     [EXISTS_E2_TAC(ref allowed); LABEL_TAC th_name safety_th]);;

let c4_main_safe_calls allowed =
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                             r),`s:x86state`) in
  [entry 19478,
   C4_MAIN_SAFE_CALL_TAC (19478,bignum_mod_n521_9_tmc)
     [rd `RDI`; rd `RSI`] "H_MODN_SAFE" allowed;
   entry (2616 + 8196),
   C4_MAIN_SAFE_CALL_TAC (2616,p521_jscalarmulbase_routines_mc)
     [rd `RSI`; rd `RDX`; rd `RCX`; rd `RDI`; rd `RAX`] "H_P256_SAFE" allowed;
   entry (2616 + 5366),
   C4_MAIN_SAFE_CALL_TAC (2616,p521_jscalarmulbase_routines_mc)
     [rd `RSI`; rd `RDX`; rd `RCX`; rd `RDI`; rd `RAX`] "H_P128_SAFE" allowed;
   entry 2616,
   C4_MAIN_SAFE_CALL_TAC (2616,p521_jscalarmulbase_routines_mc)
     [rd `RBP`; rd `R12`; rd `R13`; rd `R14`] "H_CTOP_SAFE" allowed;
   entry (2616 + 1375),
   C4_MAIN_SAFE_CALL_TAC (2616,p521_jscalarmulbase_routines_mc)
     [rd `RBP`; rd `R12`; rd `R13`; rd `R14`] "H_COL_SAFE" allowed;
   entry (2616 + 3482),
   C4_MAIN_SAFE_CALL_TAC (2616,p521_jscalarmulbase_routines_mc)
     [rd `RBP`; rd `R13`] "H_CLAST_SAFE" allowed];;

let c4_main_safe_inv = `\i s.
  read RSP s = word_add stackpointer (word 128) /\
  read RDI s = word_add stackpointer (word (i + 7728)) /\
  read RCX s = word i /\
  read (memory :> bytes64 (word_add stackpointer (word 7872))) s = res`;;

let c4_main_f_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
    APPEND (f_ev_post scalar res tables pc stackpointer)
     (APPEND
       (ENUMERATEL 16 (\i. f_ev_body scalar res tables pc stackpointer i))
       (f_ev_pre scalar res tables pc stackpointer))
    :(uarch_event)list`;;

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`84896`]
    ~keep_maychanges:true
    (assoc "p521_jscalarmulbase" subroutine_signatures)
    P521_JSCALARMULBASE_CORRECT
    P521_JSCALARMULBASE_EXEC;;

let P521_JSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           riprel32_within_bounds tables (pc + 1232) /\
           ALL (nonoverlapping (stackpointer,7896))
           [word pc,19770; word tables,84896; res,216; scalar,72] /\
           ALL (nonoverlapping (res,216)) [word pc,19770]
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc)
                    (p521_jscalarmulbase_tmc pc tables) /\
                    read RIP s = word (pc + 17) /\
                    bytes_loaded s (word tables)
                    p521_jscalarmulbase_table_data /\
                    read RSP s = word_add stackpointer (word 128) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 2598) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,72; res,216; stackpointer,7896;
                          word tables,84896]
                         [res,216; stackpointer,7896]))
               (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                MAYCHANGE
                [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                 ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
                MAYCHANGE
                [memory :> bytes (res,216);
                 memory :> bytes (stackpointer,7896)])`,
  ASSERT_CONCL_TAC full_spec THEN
  let execth = P521_JSCALARMULBASE_EXEC in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC C4_MODN_SAFE_TH "H_MODN_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[SOME_FLAGS] P521_C4_PASS256_SAFE) "H_P256_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[SOME_FLAGS] P521_C4_PASS128_SAFE) "H_P128_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[C4_FRAME_EQ] P521_C4_COLUMN_TOP_SAFE) "H_CTOP_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[C4_FRAME_EQ] P521_C4_COLUMN_SAFE) "H_COL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[C4_FRAME_EQ] P521_C4_COLUMN_LAST_SAFE) "H_CLAST_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC c4_main_f_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P521_JSCALARMULBASE_BYTES_LOADED_DATA] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `16` `pc + 648` `pc + 1197` c4_main_safe_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Before the loop ***)
    ENSURES_INIT_TAC "s0" THEN
    C4_SAFE_RUN_TAC execth (c4_main_safe_calls c4_main_safe_allowed)
     (entry 648) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body ***)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC execth (1--172) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    C4_LOOP_COND_TAC 16 THEN C4_SAFE_BODY_FINISH_TAC 16;

    (*** After the loop ***)
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC execth (1--5) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       lhand(concl th) = `read R15 s5`)) THEN
    IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    C4_SAFE_RUN_TAC execth (c4_main_safe_calls c4_main_safe_allowed)
     (entry 2598) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* The subroutine, first with the precise SIMD frame. *)

let p521_jscalarmulbase_noibt_safe_goal =
 `exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 1232) /\
        ALL (nonoverlapping (word_sub stackpointer (word 7944),7944))
        [word pc,LENGTH (p521_jscalarmulbase_tmc pc tables);
         word tables,84896; scalar,72] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH (p521_jscalarmulbase_tmc pc tables);
         word_sub stackpointer (word 7944),7952]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p521_jscalarmulbase_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p521_jscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 7944))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,72; res,216;
                         word_sub stackpointer (word 7944),7952;
                         word tables,84896]
                        [res,216; word_sub stackpointer (word 7944),7944]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 7944),7944)])`;;

let P521_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA = time prove
 (p521_c4_simd_frame 15 p521_jscalarmulbase_noibt_safe_goal,
  REWRITE_TAC[P521_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P521_JSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P521_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P521_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P521_JSCALARMULBASE_EXEC]
    P521_JSCALARMULBASE_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 7944 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P521_JSCALARMULBASE_NOIBT_SUBROUTINE_SAFE = time prove
 (p521_jscalarmulbase_noibt_safe_goal,
  P521_C4_FRAME_WEAKEN_SAFE_TAC
   P521_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA);;

let P521_JSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 1236) /\
        ALL (nonoverlapping (word_sub stackpointer (word 7944),7944))
        [word pc,LENGTH (p521_jscalarmulbase_mc pc tables);
         word tables,84896; scalar,72] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH (p521_jscalarmulbase_mc pc tables);
         word_sub stackpointer (word 7944),7952]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p521_jscalarmulbase_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p521_jscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 7944))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,72; res,216;
                         word_sub stackpointer (word 7944),7952;
                         word tables,84896]
                        [res,216; word_sub stackpointer (word 7944),7944]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 7944),7944)])`,
  REWRITE_TAC[LENGTH_P521_JSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P521_JSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P521_JSCALARMULBASE_EXEC]
      P521_JSCALARMULBASE_NOIBT_SUBROUTINE_SAFE)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 1388) /\
        ALL (nonoverlapping (word_sub stackpointer (word 8136),8136))
        [word pc,LENGTH (p521_jscalarmulbase_windows_tmc pc tables);
         word tables,84896; scalar,72] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH (p521_jscalarmulbase_windows_tmc pc tables);
         word_sub stackpointer (word 8136),8144]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p521_jscalarmulbase_windows_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p521_jscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 8136))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,72; res,216;
                         word_sub stackpointer (word 8136),8144;
                         word tables,84896]
                        [res,216; word_sub stackpointer (word 8136),8136]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 8136),8136)])`,
  P521_C4_WINDOWS_SAFE_TAC
   (p521_jscalarmulbase_windows_tmc,
    WINDOWS_P521_JSCALARMULBASE_EXEC)
   (p521_jscalarmulbase_tmc,P521_JSCALARMULBASE_EXEC,
    P521_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA)
   P521_JSCALARMULBASE_BYTES_LOADED_DATA 8136 (15,0x9c,17,31));;

let P521_JSCALARMULBASE_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 1392) /\
        ALL (nonoverlapping (word_sub stackpointer (word 8136),8136))
        [word pc,LENGTH (p521_jscalarmulbase_windows_mc pc tables);
         word tables,84896; scalar,72] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH (p521_jscalarmulbase_windows_mc pc tables);
         word_sub stackpointer (word 8136),8144]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p521_jscalarmulbase_windows_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p521_jscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 8136))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,72; res,216;
                         word_sub stackpointer (word 8136),8144;
                         word tables,84896]
                        [res,216; word_sub stackpointer (word 8136),8136]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 8136),8136)])`,
  REWRITE_TAC[LENGTH_P521_JSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P521_JSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P521_JSCALARMULBASE_EXEC]
      P521_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE)));;
