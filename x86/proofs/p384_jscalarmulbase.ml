(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-384 generator by a four-table signed  *)
(* comb (twelve columns), with all 48 table lookups done first by AVX2       *)
(* byte-plane selections, in plain (non-Montgomery) Jacobian coordinates.    *)
(* The main code recodes the scalar and calls local routines: the indices    *)
(* and masks of the lookups (digits), the 12 lookups of one table (lookup,   *)
(* calling a byte transposition), the column computations (begin for column *)
(* 11, column for columns 10..0, last for the final addition) and, from      *)
(* these, the field operations: byte-identical local copies of               *)
(* bignum_mul_p384, bignum_sqr_p384, bignum_add_p384, bignum_sub_p384 and    *)
(* bignum_half_p384, a negated addition (nadd) and a dot product a * b +     *)
(* c * d (dot). The column computations are the let-chains of the ARM proof  *)
(* of p384_jscalarmulbase_alt, whose mathematics (the representation of the  *)
(* comb states and the non-exceptional additions) is in                      *)
(* x86/proofs/utils/p384_comb4_common.ml.                                    *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/p384_scalarmulbase_common.ml";;
needs "x86/proofs/utils/p384_comb4_common.ml";;
needs "x86/proofs/bignum_mul_p384.ml";;
needs "x86/proofs/bignum_sqr_p384.ml";;
needs "x86/proofs/bignum_add_p384.ml";;
needs "x86/proofs/bignum_sub_p384.ml";;
needs "x86/proofs/bignum_half_p384.ml";;

(**** print_literal_relocs_from_elf "x86/p384/p384_jscalarmulbase.o";;
 ****)

let p384_jscalarmulbase_body : 'a. int list -> (int list -> 'a) ->
                               (string * int -> 'a) -> 'a list =
  fun prefix b ADDR -> [b(prefix @ [
  0x41; 0x57;              (* PUSH (% r15) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x81; 0xec; 0xb8; 0x13; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 5048)) *)
  0x48; 0x89; 0x3c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rdi) *)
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
  0x4c; 0x29; 0xc3;        (* SUB (% rbx) (% r8) *)
  0x48; 0xb9; 0x7a; 0xa7; 0xb0; 0x48; 0xb2; 0x0d; 0x1a; 0x58;
                           (* MOV (% rcx) (Imm64 (word 6348401684107011962)) *)
  0x4c; 0x19; 0xc9;        (* SBB (% rcx) (% r9) *)
  0x48; 0xba; 0xdf; 0x2d; 0x37; 0xf4; 0x81; 0x4d; 0x63; 0xc7;
                           (* MOV (% rdx) (Imm64 (word 14367412456785391071)) *)
  0x4c; 0x19; 0xd2;        (* SBB (% rdx) (% r10) *)
  0x48; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xdd;        (* SBB (% rbp) (% r11) *)
  0x48; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdi) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xe7;        (* SBB (% rdi) (% r12) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xe8;        (* SBB (% rax) (% r13) *)
  0x45; 0x89; 0xc6;        (* MOV (% r14d) (% r8d) *)
  0x41; 0xf7; 0xd6;        (* NOT (% r14d) *)
  0x41; 0x83; 0xe6; 0x01;  (* AND (% r14d) (Imm8 (word 1)) *)
  0x49; 0xf7; 0xde;        (* NEG (% r14) *)
  0x4c; 0x89; 0x74; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r14) *)
  0x4d; 0x85; 0xf6;        (* TEST (% r14) (% r14) *)
  0x4c; 0x0f; 0x45; 0xc3;  (* CMOVNE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x45; 0xc9;  (* CMOVNE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x45; 0xd2;  (* CMOVNE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x45; 0xdd;  (* CMOVNE (% r11) (% rbp) *)
  0x4c; 0x0f; 0x45; 0xe7;  (* CMOVNE (% r12) (% rdi) *)
  0x4c; 0x0f; 0x45; 0xe8;  (* CMOVNE (% r13) (% rax) *)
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
  0x4c; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r13) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x10;
                           (* LEA (% rsi) (%% (rsp,16)) *)
  0xe8; 0xc4; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 708)) *)
  0x4c; 0x8d; 0x3d]); ADDR ("WHOLE_READONLY_data",(-4)); b[
                           (* LEA (% r15) (Riprel (word_sx (iword (&WHOLE_READONLY_data - (&pc + &340))))) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,432)) *)
  0x49; 0x8d; 0x37;        (* LEA (% rsi) (%% (r15,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,128)) *)
  0x4d; 0x8d; 0x87; 0x00; 0xc0; 0x00; 0x00;
                           (* LEA (% r8) (%% (r15,49152)) *)
  0xe8; 0x48; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1352)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1584)) *)
  0x49; 0x8d; 0xb7; 0x00; 0x18; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r15,6144)) *)
  0x48; 0x8d; 0x54; 0x24; 0x50;
                           (* LEA (% rdx) (%% (rsp,80)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,144)) *)
  0x4d; 0x8d; 0x87; 0x00; 0xc0; 0x00; 0x00;
                           (* LEA (% r8) (%% (r15,49152)) *)
  0xe8; 0x20; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1312)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x49; 0x8d; 0xb7; 0x00; 0x30; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r15,12288)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,160)) *)
  0x4d; 0x8d; 0x87; 0x00; 0xc0; 0x00; 0x00;
                           (* LEA (% r8) (%% (r15,49152)) *)
  0xe8; 0xf8; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1272)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x30; 0x0f; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3888)) *)
  0x49; 0x8d; 0xb7; 0x00; 0x48; 0x00; 0x00;
                           (* LEA (% rsi) (%% (r15,18432)) *)
  0x48; 0x8d; 0x54; 0x24; 0x70;
                           (* LEA (% rdx) (%% (rsp,112)) *)
  0x48; 0x8d; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,176)) *)
  0x4d; 0x8d; 0x87; 0x00; 0xc0; 0x00; 0x00;
                           (* LEA (% r8) (%% (r15,49152)) *)
  0xe8; 0xd0; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1232)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1488)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0x1c; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2588)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x70; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1392)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0xaf; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3247)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1296)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0x93; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3219)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1200)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0x77; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3191)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1104)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0x5b; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3163)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1008)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0x3f; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3135)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,912)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0x23; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3107)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,816)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0x07; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3079)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,720)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0xeb; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3051)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,624)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0xcf; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3023)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,528)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0xb3; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2995)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,432)) *)
  0x49; 0x8d; 0x97; 0xc0; 0xc0; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,49344)) *)
  0xe8; 0x97; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2967)) *)
  0x48; 0x8b; 0x3c; 0x24;  (* MOV (% rdi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0xe8; 0x75; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4725)) *)
  0x48; 0x8b; 0x3c; 0x24;  (* MOV (% rdi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x47; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rdi,48))) *)
  0x48; 0x8b; 0x4f; 0x38;  (* MOV (% rcx) (Memop Quadword (%% (rdi,56))) *)
  0x48; 0x8b; 0x57; 0x40;  (* MOV (% rdx) (Memop Quadword (%% (rdi,64))) *)
  0x4c; 0x8b; 0x47; 0x48;  (* MOV (% r8) (Memop Quadword (%% (rdi,72))) *)
  0x4c; 0x8b; 0x4f; 0x50;  (* MOV (% r9) (Memop Quadword (%% (rdi,80))) *)
  0x4c; 0x8b; 0x57; 0x58;  (* MOV (% r10) (Memop Quadword (%% (rdi,88))) *)
  0x49; 0x89; 0xc3;        (* MOV (% r11) (% rax) *)
  0x49; 0x09; 0xcb;        (* OR (% r11) (% rcx) *)
  0x49; 0x09; 0xd3;        (* OR (% r11) (% rdx) *)
  0x4d; 0x09; 0xc3;        (* OR (% r11) (% r8) *)
  0x4d; 0x09; 0xcb;        (* OR (% r11) (% r9) *)
  0x4d; 0x09; 0xd3;        (* OR (% r11) (% r10) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x4c; 0x23; 0x5c; 0x24; 0x08;
                           (* AND (% r11) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0xbb; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967295)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x48; 0xbd; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x19; 0xcd;        (* SBB (% rbp) (% rcx) *)
  0x49; 0xc7; 0xc4; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r12) (Imm32 (word 4294967294)) *)
  0x49; 0x19; 0xd4;        (* SBB (% r12) (% rdx) *)
  0x49; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r13) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xc5;        (* SBB (% r13) (% r8) *)
  0x49; 0xc7; 0xc6; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r14) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xce;        (* SBB (% r14) (% r9) *)
  0x49; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r15) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xd7;        (* SBB (% r15) (% r10) *)
  0x4d; 0x85; 0xdb;        (* TEST (% r11) (% r11) *)
  0x48; 0x0f; 0x45; 0xc3;  (* CMOVNE (% rax) (% rbx) *)
  0x48; 0x0f; 0x45; 0xcd;  (* CMOVNE (% rcx) (% rbp) *)
  0x49; 0x0f; 0x45; 0xd4;  (* CMOVNE (% rdx) (% r12) *)
  0x4d; 0x0f; 0x45; 0xc5;  (* CMOVNE (% r8) (% r13) *)
  0x4d; 0x0f; 0x45; 0xce;  (* CMOVNE (% r9) (% r14) *)
  0x4d; 0x0f; 0x45; 0xd7;  (* CMOVNE (% r10) (% r15) *)
  0x48; 0x89; 0x47; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% rax) *)
  0x48; 0x89; 0x4f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% rcx) *)
  0x48; 0x89; 0x57; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% rdx) *)
  0x4c; 0x89; 0x47; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% r9) *)
  0x4c; 0x89; 0x57; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% r10) *)
  0x48; 0x81; 0xc4; 0xb8; 0x13; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 5048)) *)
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
  0xc5; 0xf9; 0xef; 0xc0;  (* VPXOR (%_% xmm0) (%_% xmm0) (%_% xmm0) *)
  0xc5; 0xf1; 0xef; 0xc9;  (* VPXOR (%_% xmm1) (%_% xmm1) (%_% xmm1) *)
  0xc5; 0xe9; 0xef; 0xd2;  (* VPXOR (%_% xmm2) (%_% xmm2) (%_% xmm2) *)
  0xc5; 0xe1; 0xef; 0xdb;  (* VPXOR (%_% xmm3) (%_% xmm3) (%_% xmm3) *)
  0xc5; 0xd9; 0xef; 0xe4;  (* VPXOR (%_% xmm4) (%_% xmm4) (%_% xmm4) *)
  0xc5; 0xd1; 0xef; 0xed;  (* VPXOR (%_% xmm5) (%_% xmm5) (%_% xmm5) *)
  0xc5; 0xc9; 0xef; 0xf6;  (* VPXOR (%_% xmm6) (%_% xmm6) (%_% xmm6) *)
  0xc5; 0xc1; 0xef; 0xff;  (* VPXOR (%_% xmm7) (%_% xmm7) (%_% xmm7) *)
  0xc4; 0x41; 0x31; 0xef; 0xc9;
                           (* VPXOR (%_% xmm9) (%_% xmm9) (%_% xmm9) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe1; 0x14;
                           (* BT (% r9) (Imm8 (word 20)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe1; 0x08;
                           (* BT (% r9) (Imm8 (word 8)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3c;
                           (* BT (% r8) (Imm8 (word 60)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe0; 0x30;
                           (* BT (% r8) (Imm8 (word 48)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe0; 0x24;
                           (* BT (% r8) (Imm8 (word 36)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe0; 0x18;
                           (* BT (% r8) (Imm8 (word 24)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe0; 0x0c;
                           (* BT (% r8) (Imm8 (word 12)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe0; 0x00;
                           (* BT (% r8) (Imm8 (word 0)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x89; 0xc8;              (* MOV (% eax) (% ecx) *)
  0xc1; 0xe8; 0x07;        (* SHR (% eax) (Imm8 (word 7)) *)
  0x83; 0xe8; 0x01;        (* SUB (% eax) (Imm8 (word 1)) *)
  0x31; 0xc8;              (* XOR (% eax) (% ecx) *)
  0x83; 0xe0; 0x7f;        (* AND (% eax) (Imm8 (word 127)) *)
  0x48; 0xc1; 0xe0; 0x38;  (* SHL (% rax) (Imm8 (word 56)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc0; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rax) (Imm8 (word 1)) *)
  0xc5; 0xf9; 0x73; 0xd8; 0x01;
                           (* VPSRLDQ (%_% xmm0) (%_% xmm0) (Imm8 (word 1)) *)
  0xc4; 0xc1; 0x79; 0xeb; 0xc0;
                           (* VPOR (%_% xmm0) (%_% xmm0) (%_% xmm8) *)
  0xc1; 0xe9; 0x07;        (* SHR (% ecx) (Imm8 (word 7)) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0xc1; 0xe1; 0x38;  (* SHL (% rcx) (Imm8 (word 56)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc1; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rcx) (Imm8 (word 1)) *)
  0xc5; 0xd9; 0x73; 0xdc; 0x01;
                           (* VPSRLDQ (%_% xmm4) (%_% xmm4) (Imm8 (word 1)) *)
  0xc4; 0xc1; 0x59; 0xeb; 0xe0;
                           (* VPOR (%_% xmm4) (%_% xmm4) (%_% xmm8) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe2; 0x34;
                           (* BT (% r10) (Imm8 (word 52)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe2; 0x28;
                           (* BT (% r10) (Imm8 (word 40)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe2; 0x1c;
                           (* BT (% r10) (Imm8 (word 28)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe2; 0x10;
                           (* BT (% r10) (Imm8 (word 16)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe2; 0x04;
                           (* BT (% r10) (Imm8 (word 4)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe1; 0x38;
                           (* BT (% r9) (Imm8 (word 56)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe1; 0x2c;
                           (* BT (% r9) (Imm8 (word 44)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe1; 0x20;
                           (* BT (% r9) (Imm8 (word 32)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x89; 0xc8;              (* MOV (% eax) (% ecx) *)
  0xc1; 0xe8; 0x07;        (* SHR (% eax) (Imm8 (word 7)) *)
  0x83; 0xe8; 0x01;        (* SUB (% eax) (Imm8 (word 1)) *)
  0x31; 0xc8;              (* XOR (% eax) (% ecx) *)
  0x83; 0xe0; 0x7f;        (* AND (% eax) (Imm8 (word 127)) *)
  0x48; 0xc1; 0xe0; 0x38;  (* SHL (% rax) (Imm8 (word 56)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc0; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rax) (Imm8 (word 1)) *)
  0xc5; 0xf1; 0x73; 0xd9; 0x01;
                           (* VPSRLDQ (%_% xmm1) (%_% xmm1) (Imm8 (word 1)) *)
  0xc4; 0xc1; 0x71; 0xeb; 0xc8;
                           (* VPOR (%_% xmm1) (%_% xmm1) (%_% xmm8) *)
  0xc1; 0xe9; 0x07;        (* SHR (% ecx) (Imm8 (word 7)) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0xc1; 0xe1; 0x38;  (* SHL (% rcx) (Imm8 (word 56)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc1; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rcx) (Imm8 (word 1)) *)
  0xc5; 0xd1; 0x73; 0xdd; 0x01;
                           (* VPSRLDQ (%_% xmm5) (%_% xmm5) (Imm8 (word 1)) *)
  0xc4; 0xc1; 0x51; 0xeb; 0xe8;
                           (* VPOR (%_% xmm5) (%_% xmm5) (%_% xmm8) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe3; 0x14;
                           (* BT (% rbx) (Imm8 (word 20)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe3; 0x08;
                           (* BT (% rbx) (Imm8 (word 8)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe3; 0x3c;
                           (* BT (% r11) (Imm8 (word 60)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe3; 0x30;
                           (* BT (% r11) (Imm8 (word 48)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe3; 0x24;
                           (* BT (% r11) (Imm8 (word 36)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe3; 0x18;
                           (* BT (% r11) (Imm8 (word 24)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe3; 0x0c;
                           (* BT (% r11) (Imm8 (word 12)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x49; 0x0f; 0xba; 0xe3; 0x00;
                           (* BT (% r11) (Imm8 (word 0)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x89; 0xc8;              (* MOV (% eax) (% ecx) *)
  0xc1; 0xe8; 0x07;        (* SHR (% eax) (Imm8 (word 7)) *)
  0x83; 0xe8; 0x01;        (* SUB (% eax) (Imm8 (word 1)) *)
  0x31; 0xc8;              (* XOR (% eax) (% ecx) *)
  0x83; 0xe0; 0x7f;        (* AND (% eax) (Imm8 (word 127)) *)
  0x48; 0xc1; 0xe0; 0x38;  (* SHL (% rax) (Imm8 (word 56)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc0; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rax) (Imm8 (word 1)) *)
  0xc5; 0xe9; 0x73; 0xda; 0x01;
                           (* VPSRLDQ (%_% xmm2) (%_% xmm2) (Imm8 (word 1)) *)
  0xc4; 0xc1; 0x69; 0xeb; 0xd0;
                           (* VPOR (%_% xmm2) (%_% xmm2) (%_% xmm8) *)
  0xc1; 0xe9; 0x07;        (* SHR (% ecx) (Imm8 (word 7)) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0xc1; 0xe1; 0x38;  (* SHL (% rcx) (Imm8 (word 56)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc1; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rcx) (Imm8 (word 1)) *)
  0xc5; 0xc9; 0x73; 0xde; 0x01;
                           (* VPSRLDQ (%_% xmm6) (%_% xmm6) (Imm8 (word 1)) *)
  0xc4; 0xc1; 0x49; 0xeb; 0xf0;
                           (* VPOR (%_% xmm6) (%_% xmm6) (%_% xmm8) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe5; 0x34;
                           (* BT (% rbp) (Imm8 (word 52)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe5; 0x28;
                           (* BT (% rbp) (Imm8 (word 40)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe5; 0x1c;
                           (* BT (% rbp) (Imm8 (word 28)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe5; 0x10;
                           (* BT (% rbp) (Imm8 (word 16)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe5; 0x04;
                           (* BT (% rbp) (Imm8 (word 4)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe3; 0x38;
                           (* BT (% rbx) (Imm8 (word 56)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe3; 0x2c;
                           (* BT (% rbx) (Imm8 (word 44)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x48; 0x0f; 0xba; 0xe3; 0x20;
                           (* BT (% rbx) (Imm8 (word 32)) *)
  0x11; 0xc9;              (* ADC (% ecx) (% ecx) *)
  0x89; 0xc8;              (* MOV (% eax) (% ecx) *)
  0xc1; 0xe8; 0x07;        (* SHR (% eax) (Imm8 (word 7)) *)
  0x83; 0xe8; 0x01;        (* SUB (% eax) (Imm8 (word 1)) *)
  0x31; 0xc8;              (* XOR (% eax) (% ecx) *)
  0x83; 0xe0; 0x7f;        (* AND (% eax) (Imm8 (word 127)) *)
  0x48; 0xc1; 0xe0; 0x38;  (* SHL (% rax) (Imm8 (word 56)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc0; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rax) (Imm8 (word 1)) *)
  0xc5; 0xe1; 0x73; 0xdb; 0x01;
                           (* VPSRLDQ (%_% xmm3) (%_% xmm3) (Imm8 (word 1)) *)
  0xc4; 0xc1; 0x61; 0xeb; 0xd8;
                           (* VPOR (%_% xmm3) (%_% xmm3) (%_% xmm8) *)
  0xc1; 0xe9; 0x07;        (* SHR (% ecx) (Imm8 (word 7)) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0xc1; 0xe1; 0x38;  (* SHL (% rcx) (Imm8 (word 56)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc1; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rcx) (Imm8 (word 1)) *)
  0xc5; 0xc1; 0x73; 0xdf; 0x01;
                           (* VPSRLDQ (%_% xmm7) (%_% xmm7) (Imm8 (word 1)) *)
  0xc4; 0xc1; 0x41; 0xeb; 0xf8;
                           (* VPOR (%_% xmm7) (%_% xmm7) (%_% xmm8) *)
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
  0x48; 0xd1; 0xed;        (* SHR (% rbp) (Imm8 (word 1)) *)
  0x48; 0x83; 0xc6; 0x01;  (* ADD (% rsi) (Imm8 (word 1)) *)
  0x48; 0x83; 0xfe; 0x0c;  (* CMP (% rsi) (Imm8 (word 12)) *)
  0x0f; 0x85; 0x02; 0xfe; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966786)) *)
  0xb8; 0x00; 0x00; 0x00; 0xff;
                           (* MOV (% eax) (Imm32 (word 4278190080)) *)
  0xc4; 0x63; 0xb1; 0x22; 0xc0; 0x01;
                           (* VPINSRQ (%_% xmm8) (%_% xmm9) (% rax) (Imm8 (word 1)) *)
  0xc5; 0xf9; 0x73; 0xd8; 0x04;
                           (* VPSRLDQ (%_% xmm0) (%_% xmm0) (Imm8 (word 4)) *)
  0xc5; 0xfa; 0x7f; 0x07;  (* VMOVDQU (Memop Word128 (%% (rdi,0))) (%_% xmm0) *)
  0xc5; 0xf1; 0x73; 0xd9; 0x04;
                           (* VPSRLDQ (%_% xmm1) (%_% xmm1) (Imm8 (word 4)) *)
  0xc5; 0xfa; 0x7f; 0x4f; 0x10;
                           (* VMOVDQU (Memop Word128 (%% (rdi,16))) (%_% xmm1) *)
  0xc5; 0xe9; 0x73; 0xda; 0x04;
                           (* VPSRLDQ (%_% xmm2) (%_% xmm2) (Imm8 (word 4)) *)
  0xc5; 0xfa; 0x7f; 0x57; 0x20;
                           (* VMOVDQU (Memop Word128 (%% (rdi,32))) (%_% xmm2) *)
  0xc5; 0xe1; 0x73; 0xdb; 0x04;
                           (* VPSRLDQ (%_% xmm3) (%_% xmm3) (Imm8 (word 4)) *)
  0xc5; 0xfa; 0x7f; 0x5f; 0x30;
                           (* VMOVDQU (Memop Word128 (%% (rdi,48))) (%_% xmm3) *)
  0xc5; 0xd9; 0x73; 0xdc; 0x04;
                           (* VPSRLDQ (%_% xmm4) (%_% xmm4) (Imm8 (word 4)) *)
  0xc4; 0xc1; 0x59; 0xef; 0xe0;
                           (* VPXOR (%_% xmm4) (%_% xmm4) (%_% xmm8) *)
  0xc5; 0xfa; 0x7f; 0x67; 0x40;
                           (* VMOVDQU (Memop Word128 (%% (rdi,64))) (%_% xmm4) *)
  0xc5; 0xd1; 0x73; 0xdd; 0x04;
                           (* VPSRLDQ (%_% xmm5) (%_% xmm5) (Imm8 (word 4)) *)
  0xc4; 0xc1; 0x51; 0xef; 0xe8;
                           (* VPXOR (%_% xmm5) (%_% xmm5) (%_% xmm8) *)
  0xc5; 0xfa; 0x7f; 0x6f; 0x50;
                           (* VMOVDQU (Memop Word128 (%% (rdi,80))) (%_% xmm5) *)
  0xc5; 0xc9; 0x73; 0xde; 0x04;
                           (* VPSRLDQ (%_% xmm6) (%_% xmm6) (Imm8 (word 4)) *)
  0xc4; 0xc1; 0x49; 0xef; 0xf0;
                           (* VPXOR (%_% xmm6) (%_% xmm6) (%_% xmm8) *)
  0xc5; 0xfa; 0x7f; 0x77; 0x60;
                           (* VMOVDQU (Memop Word128 (%% (rdi,96))) (%_% xmm6) *)
  0xc5; 0xc1; 0x73; 0xdf; 0x04;
                           (* VPSRLDQ (%_% xmm7) (%_% xmm7) (Imm8 (word 4)) *)
  0xc4; 0xc1; 0x41; 0xef; 0xf8;
                           (* VPXOR (%_% xmm7) (%_% xmm7) (%_% xmm8) *)
  0xc5; 0xfa; 0x7f; 0x7f; 0x70;
                           (* VMOVDQU (Memop Word128 (%% (rdi,112))) (%_% xmm7) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x48; 0x81; 0xec; 0x08; 0x06; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 1544)) *)
  0xc5; 0xfa; 0x6f; 0x02;  (* VMOVDQU (%_% xmm0) (Memop Word128 (%% (rdx,0))) *)
  0xc4; 0xe3; 0x7d; 0x38; 0xc0; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (%_% xmm0) (Imm8 (word 1)) *)
  0xc5; 0xc1; 0xef; 0xff;  (* VPXOR (%_% xmm7) (%_% xmm7) (%_% xmm7) *)
  0xc5; 0xfa; 0x6f; 0x31;  (* VMOVDQU (%_% xmm6) (Memop Word128 (%% (rcx,0))) *)
  0xc4; 0xe3; 0x45; 0x38; 0xfe; 0x01;
                           (* VINSERTI128 (%_% ymm7) (%_% ymm7) (%_% xmm6) (Imm8 (word 1)) *)
  0xc4; 0x41; 0x7d; 0xef; 0x00;
                           (* VPXOR (%_% ymm8) (%_% ymm0) (Memop Word256 (%% (r8,0))) *)
  0xc4; 0x41; 0x3d; 0xfc; 0x80; 0x80; 0x00; 0x00; 0x00;
                           (* VPADDB (%_% ymm8) (%_% ymm8) (Memop Word256 (%% (r8,128))) *)
  0xc4; 0x41; 0x7d; 0xef; 0x48; 0x20;
                           (* VPXOR (%_% ymm9) (%_% ymm0) (Memop Word256 (%% (r8,32))) *)
  0xc4; 0x41; 0x35; 0xfc; 0x88; 0x80; 0x00; 0x00; 0x00;
                           (* VPADDB (%_% ymm9) (%_% ymm9) (Memop Word256 (%% (r8,128))) *)
  0xc4; 0x41; 0x7d; 0xef; 0x50; 0x40;
                           (* VPXOR (%_% ymm10) (%_% ymm0) (Memop Word256 (%% (r8,64))) *)
  0xc4; 0x41; 0x2d; 0xfc; 0x90; 0x80; 0x00; 0x00; 0x00;
                           (* VPADDB (%_% ymm10) (%_% ymm10) (Memop Word256 (%% (r8,128))) *)
  0xc4; 0x41; 0x7d; 0xef; 0x58; 0x60;
                           (* VPXOR (%_% ymm11) (%_% ymm0) (Memop Word256 (%% (r8,96))) *)
  0xc4; 0x41; 0x25; 0xfc; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* VPADDB (%_% ymm11) (%_% ymm11) (Memop Word256 (%% (r8,128))) *)
  0x48; 0x89; 0xe2;        (* MOV (% rdx) (% rsp) *)
  0xb9; 0x30; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 48)) *)
  0xc5; 0xfe; 0x6f; 0x0e;  (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsi,0))) *)
  0xc4; 0xc2; 0x75; 0x00; 0xc8;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm8) *)
  0xc5; 0xfe; 0x6f; 0x5e; 0x20;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsi,32))) *)
  0xc4; 0xc2; 0x65; 0x00; 0xd9;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm9) *)
  0xc5; 0xf5; 0xef; 0xcb;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x5e; 0x40;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsi,64))) *)
  0xc4; 0xc2; 0x65; 0x00; 0xda;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm10) *)
  0xc5; 0xf5; 0xef; 0xcb;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x5e; 0x60;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsi,96))) *)
  0xc4; 0xc2; 0x65; 0x00; 0xdb;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm11) *)
  0xc5; 0xf5; 0xef; 0xcb;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfe; 0x6f; 0x96; 0x00; 0x60; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsi,24576))) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd0;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm8) *)
  0xc5; 0xfe; 0x6f; 0xa6; 0x20; 0x60; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm4) (Memop Word256 (%% (rsi,24608))) *)
  0xc4; 0xc2; 0x5d; 0x00; 0xe1;
                           (* VPSHUFB (%_% ymm4) (%_% ymm4) (%_% ymm9) *)
  0xc5; 0xed; 0xef; 0xd4;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm4) *)
  0xc5; 0xfe; 0x6f; 0xa6; 0x40; 0x60; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm4) (Memop Word256 (%% (rsi,24640))) *)
  0xc4; 0xc2; 0x5d; 0x00; 0xe2;
                           (* VPSHUFB (%_% ymm4) (%_% ymm4) (%_% ymm10) *)
  0xc5; 0xed; 0xef; 0xd4;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm4) *)
  0xc5; 0xfe; 0x6f; 0xa6; 0x60; 0x60; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm4) (Memop Word256 (%% (rsi,24672))) *)
  0xc4; 0xc2; 0x5d; 0x00; 0xe3;
                           (* VPSHUFB (%_% ymm4) (%_% ymm4) (%_% ymm11) *)
  0xc5; 0xed; 0xef; 0xd4;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm4) *)
  0xc4; 0xe3; 0x75; 0x46; 0xda; 0x20;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm1) (%_% ymm2) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x75; 0x46; 0xe2; 0x31;
                           (* VPERM2I128 (%_% ymm4) (%_% ymm1) (%_% ymm2) (Imm8 (word 49)) *)
  0xc5; 0xe5; 0xef; 0xdc;  (* VPXOR (%_% ymm3) (%_% ymm3) (%_% ymm4) *)
  0xc5; 0xe5; 0xef; 0xdf;  (* VPXOR (%_% ymm3) (%_% ymm3) (%_% ymm7) *)
  0xc5; 0xfe; 0x7f; 0x1a;  (* VMOVDQU (Memop Word256 (%% (rdx,0))) (%_% ymm3) *)
  0x48; 0x81; 0xc6; 0x80; 0x00; 0x00; 0x00;
                           (* ADD (% rsi) (Imm32 (word 128)) *)
  0x48; 0x83; 0xc2; 0x20;  (* ADD (% rdx) (Imm8 (word 32)) *)
  0x83; 0xe9; 0x01;        (* SUB (% ecx) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x61; 0xff; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294967137)) *)
  0x49; 0x8d; 0x90; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r8,160)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x2d; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 45)) *)
  0x48; 0x83; 0xc7; 0x10;  (* ADD (% rdi) (Imm8 (word 16)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,512)) *)
  0xe8; 0x1c; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 28)) *)
  0x48; 0x83; 0xc7; 0x10;  (* ADD (% rdi) (Imm8 (word 16)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1024)) *)
  0xe8; 0x0b; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 11)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x48; 0x81; 0xc4; 0x08; 0x06; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 1544)) *)
  0xc3;                    (* RET *)
  0x48; 0x81; 0xec; 0x88; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 392)) *)
  0xc5; 0x7e; 0x6f; 0x3a;  (* VMOVDQU (%_% ymm15) (Memop Word256 (%% (rdx,0))) *)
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
  0xc5; 0xfe; 0x7f; 0x44; 0x24; 0x60;
                           (* VMOVDQU (Memop Word256 (%% (rsp,96))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,128))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,160))) (%_% ymm2) *)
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
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,192))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,224))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,256))) (%_% ymm2) *)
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
  0xc5; 0xfe; 0x7f; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,288))) (%_% ymm0) *)
  0xc4; 0xc2; 0x75; 0x00; 0xcf;
                           (* VPSHUFB (%_% ymm1) (%_% ymm1) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x8c; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,320))) (%_% ymm1) *)
  0xc4; 0xc2; 0x6d; 0x00; 0xd7;
                           (* VPSHUFB (%_% ymm2) (%_% ymm2) (%_% ymm15) *)
  0xc5; 0xfe; 0x7f; 0x94; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,352))) (%_% ymm2) *)
  0xc5; 0xfe; 0x6f; 0x04; 0x24;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,0))) *)
  0xc5; 0xfe; 0x6f; 0x4c; 0x24; 0x60;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,96))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,192))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,288))) *)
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
  0xc4; 0xe3; 0x7d; 0x39; 0x47; 0x30; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,48))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x4f; 0x60;
                           (* VMOVDQU (Memop Word128 (%% (rdi,96))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x90; 0x00; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,144))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,192))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xf0; 0x00; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,240))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,288))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x50; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,336))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x44; 0x24; 0x20;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,32))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,128))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,224))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,320))) *)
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
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0xb0; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,432))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,480))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x10; 0x02; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,528))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,576))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x70; 0x02; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,624))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,672))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xd0; 0x02; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,720))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfe; 0x6f; 0x44; 0x24; 0x40;
                           (* VMOVDQU (%_% ymm0) (Memop Word256 (%% (rsp,64))) *)
  0xc5; 0xfe; 0x6f; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm1) (Memop Word256 (%% (rsp,160))) *)
  0xc5; 0xfe; 0x6f; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm2) (Memop Word256 (%% (rsp,256))) *)
  0xc5; 0xfe; 0x6f; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm3) (Memop Word256 (%% (rsp,352))) *)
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
  0xc4; 0xe3; 0x7d; 0x39; 0x87; 0x30; 0x03; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,816))) (%_% ymm0) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,864))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x90; 0x03; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,912))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,960))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xf0; 0x03; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1008))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0x20; 0x04; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,1056))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x50; 0x04; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,1104))) (%_% ymm3) (Imm8 (word 1)) *)
  0x48; 0x81; 0xc4; 0x88; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 392)) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x81; 0xec; 0xe0; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 480)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb5; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1152)) *)
  0x48; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (rbp,0)) *)
  0xe8; 0xfd; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4861)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb5; 0x80; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,3456)) *)
  0x48; 0x8d; 0x95; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,2304)) *)
  0xe8; 0xe5; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4837)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x95; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,1152)) *)
  0xe8; 0x32; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4658)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb5; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2304)) *)
  0x48; 0x8d; 0x95; 0x80; 0x0d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,3456)) *)
  0xe8; 0x17; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4631)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb5; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1200)) *)
  0x48; 0x8d; 0x55; 0x30;  (* LEA (% rdx) (%% (rbp,48)) *)
  0xe8; 0x9d; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4765)) *)
  0x48; 0x8d; 0xbb; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x64; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2660)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0x4a; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2634)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb3; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x93; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,192)) *)
  0xe8; 0x32; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2610)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0x15; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2581)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0xb3; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0xe8; 0xfc; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2556)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0xe8; 0xe5; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2533)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0xe8; 0xce; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2510)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb5; 0xb0; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,3504)) *)
  0x48; 0x8d; 0x95; 0x30; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,2352)) *)
  0xe8; 0xda; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4570)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x75; 0x30;  (* LEA (% rsi) (%% (rbp,48)) *)
  0x48; 0x8d; 0x95; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,1200)) *)
  0xe8; 0x24; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4388)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,384)) *)
  0x48; 0x8d; 0xb5; 0x30; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2352)) *)
  0x48; 0x8d; 0x95; 0xb0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,3504)) *)
  0xe8; 0x09; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4361)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,336)) *)
  0xe8; 0x8a; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4490)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0xe8; 0x50; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2384)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,432)) *)
  0x48; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,336)) *)
  0xe8; 0x5c; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4444)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0x4c; 0x89; 0xe2;        (* MOV (% rdx) (% r12) *)
  0xe8; 0x48; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4424)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,384)) *)
  0x4c; 0x89; 0xe2;        (* MOV (% rdx) (% r12) *)
  0xe8; 0x33; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4403)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,336)) *)
  0xe8; 0x1b; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4379)) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,288)) *)
  0x48; 0x8d; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,240)) *)
  0x4c; 0x8d; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% r8) (%% (rsp,144)) *)
  0xe8; 0xa2; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4770)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0xe8; 0xe6; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3302)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xcf; 0x10; 0x00; 0x00;
                           (* CALL (Imm32 (word 4303)) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xb9; 0x10; 0x00; 0x00;
                           (* CALL (Imm32 (word 4281)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xa7; 0x10; 0x00; 0x00;
                           (* CALL (Imm32 (word 4263)) *)
  0x48; 0x8d; 0xbb; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,288)) *)
  0x48; 0x8d; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,192)) *)
  0x4c; 0x8d; 0x04; 0x24;  (* LEA (% r8) (%% (rsp,0)) *)
  0xe8; 0x2e; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4654)) *)
  0x48; 0x81; 0xc4; 0xe0; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 480)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x48; 0x81; 0xec; 0x00; 0x03; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 768)) *)
  0x48; 0x89; 0xfb;        (* MOV (% rbx) (% rdi) *)
  0x48; 0x89; 0xf5;        (* MOV (% rbp) (% rsi) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb5; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1200)) *)
  0x48; 0x8d; 0x55; 0x30;  (* LEA (% rdx) (%% (rbp,48)) *)
  0xe8; 0x4e; 0x10; 0x00; 0x00;
                           (* CALL (Imm32 (word 4174)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb5; 0xb0; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,3504)) *)
  0x48; 0x8d; 0x95; 0x30; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,2352)) *)
  0xe8; 0x36; 0x10; 0x00; 0x00;
                           (* CALL (Imm32 (word 4150)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x75; 0x30;  (* LEA (% rsi) (%% (rbp,48)) *)
  0x48; 0x8d; 0x95; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,1200)) *)
  0xe8; 0x83; 0x0f; 0x00; 0x00;
                           (* CALL (Imm32 (word 3971)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb5; 0x30; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2352)) *)
  0x48; 0x8d; 0x95; 0xb0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,3504)) *)
  0xe8; 0x68; 0x0f; 0x00; 0x00;
                           (* CALL (Imm32 (word 3944)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb5; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,1152)) *)
  0x48; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (rbp,0)) *)
  0xe8; 0xee; 0x0f; 0x00; 0x00;
                           (* CALL (Imm32 (word 4078)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb5; 0x80; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,3456)) *)
  0x48; 0x8d; 0x95; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,2304)) *)
  0xe8; 0xd3; 0x0f; 0x00; 0x00;
                           (* CALL (Imm32 (word 4051)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x13;        (* LEA (% rdx) (%% (rbx,0)) *)
  0xe8; 0xbf; 0x0f; 0x00; 0x00;
                           (* CALL (Imm32 (word 4031)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,336)) *)
  0x48; 0x8d; 0xb3; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x53; 0x30;  (* LEA (% rdx) (%% (rbx,48)) *)
  0xe8; 0xa7; 0x0f; 0x00; 0x00;
                           (* CALL (Imm32 (word 4007)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,384)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x53; 0x60;  (* LEA (% rdx) (%% (rbx,96)) *)
  0xe8; 0xf5; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3829)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,432)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x95; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,1152)) *)
  0xe8; 0xdd; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3805)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,480)) *)
  0x48; 0x8d; 0xb5; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbp,2304)) *)
  0x48; 0x8d; 0x95; 0x80; 0x0d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbp,3456)) *)
  0xe8; 0xc2; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3778)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,528)) *)
  0x48; 0x8d; 0x73; 0x30;  (* LEA (% rsi) (%% (rbx,48)) *)
  0x48; 0x8d; 0x93; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,144)) *)
  0xe8; 0xaa; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3754)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,576)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0x07; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1799)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,624)) *)
  0x48; 0x8d; 0xb3; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,288)) *)
  0xe8; 0xeb; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1771)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,672)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0x4c; 0x89; 0xe2;        (* MOV (% rdx) (% r12) *)
  0xe8; 0xfa; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3834)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0x4c; 0x89; 0xe2;        (* MOV (% rdx) (% r12) *)
  0xe8; 0xe5; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3813)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x94; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,624)) *)
  0xe8; 0xa4; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1700)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,624)) *)
  0xe8; 0x87; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1671)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,576)) *)
  0xe8; 0x6a; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1642)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,576)) *)
  0xe8; 0x4d; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1613)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,336)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x34; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1588)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0xe8; 0x1e; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1566)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb3; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0x05; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1541)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0xe8; 0x15; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2581)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x74; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3700)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0xbe; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1470)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,384)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0xa1; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1441)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0xb4; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2484)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,384)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0xe8; 0x9f; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2463)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,576)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0x60; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1376)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,624)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,432)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0x43; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1347)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,480)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0x26; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1318)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,384)) *)
  0x48; 0x8d; 0x94; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,624)) *)
  0xe8; 0x2d; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3373)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,384)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x94; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,624)) *)
  0xe8; 0x10; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3344)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,384)) *)
  0x48; 0x8d; 0x94; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,624)) *)
  0xe8; 0xf3; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3315)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,480)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xe3; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2275)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,624)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,672)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,576)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,336)) *)
  0x4c; 0x8d; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% r8) (%% (rsp,240)) *)
  0xe8; 0x61; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3681)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,288)) *)
  0xe8; 0xa1; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2209)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,336)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,480)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,432)) *)
  0xe8; 0x83; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3203)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,480)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0x66; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3174)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,432)) *)
  0xe8; 0x49; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3145)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,336)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,480)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0x2c; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3116)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,480)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,432)) *)
  0xe8; 0x0f; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3087)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,432)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0xf2; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3058)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,384)) *)
  0x48; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,336)) *)
  0xe8; 0xd5; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3029)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,672)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,336)) *)
  0xe8; 0xb8; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3000)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,720)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,384)) *)
  0x48; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,336)) *)
  0xe8; 0x8c; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3212)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,384)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x94; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,336)) *)
  0xe8; 0x6f; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3183)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,576)) *)
  0x48; 0x8d; 0x0c; 0x24;  (* LEA (% rcx) (%% (rsp,0)) *)
  0x4c; 0x8d; 0x84; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% r8) (%% (rsp,480)) *)
  0xe8; 0x04; 0x0d; 0x00; 0x00;
                           (* CALL (Imm32 (word 3332)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,432)) *)
  0x48; 0x8d; 0x8c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,144)) *)
  0x4c; 0x8d; 0x84; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% r8) (%% (rsp,528)) *)
  0xe8; 0xdb; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3291)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,672)) *)
  0xe8; 0xf1; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 753)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x04; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1796)) *)
  0x48; 0x8d; 0xbb; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xc9; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 713)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,624)) *)
  0xe8; 0xd7; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2775)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0xe8; 0xbe; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2750)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,672)) *)
  0xe8; 0x80; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 640)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0xe8; 0x66; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 614)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,336)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x49; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 585)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x2f; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 559)) *)
  0x48; 0x8d; 0x3b;        (* LEA (% rdi) (%% (rbx,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,720)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0x48; 0x8d; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,240)) *)
  0x4c; 0x8d; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% r8) (%% (rsp,240)) *)
  0xe8; 0xd7; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3031)) *)
  0x48; 0x8d; 0x7b; 0x60;  (* LEA (% rdi) (%% (rbx,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,384)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x30;
                           (* LEA (% rcx) (%% (rsp,48)) *)
  0x4c; 0x8d; 0x44; 0x24; 0x30;
                           (* LEA (% r8) (%% (rsp,48)) *)
  0xe8; 0xb4; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2996)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x13;        (* LEA (% rdx) (%% (rbx,0)) *)
  0xe8; 0xf3; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2547)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x53; 0x60;  (* LEA (% rdx) (%% (rbx,96)) *)
  0xe8; 0xda; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2522)) *)
  0x48; 0x8d; 0x7b; 0x30;  (* LEA (% rdi) (%% (rbx,48)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,288)) *)
  0x48; 0x8d; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rsp,240)) *)
  0x4c; 0x8d; 0x44; 0x24; 0x60;
                           (* LEA (% r8) (%% (rsp,96)) *)
  0xe8; 0x64; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2916)) *)
  0x48; 0x8d; 0xbb; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,288)) *)
  0x48; 0x8d; 0x4c; 0x24; 0x30;
                           (* LEA (% rcx) (%% (rsp,48)) *)
  0x4c; 0x8d; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% r8) (%% (rsp,144)) *)
  0xe8; 0x3f; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2879)) *)
  0x48; 0x81; 0xc4; 0x00; 0x03; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 768)) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x48; 0x81; 0xec; 0x58; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 344)) *)
  0x48; 0x89; 0xfd;        (* MOV (% rbp) (% rdi) *)
  0x48; 0x89; 0xf3;        (* MOV (% rbx) (% rsi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x73; 0x60;  (* LEA (% rsi) (%% (rbx,96)) *)
  0x48; 0x8d; 0x13;        (* LEA (% rdx) (%% (rbx,0)) *)
  0xe8; 0x68; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2408)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb3; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,144)) *)
  0x48; 0x8d; 0x53; 0x30;  (* LEA (% rdx) (%% (rbx,48)) *)
  0xe8; 0x53; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2387)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x33;        (* LEA (% rsi) (%% (rbx,0)) *)
  0x48; 0x8d; 0x53; 0x60;  (* LEA (% rdx) (%% (rbx,96)) *)
  0xe8; 0xa4; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2212)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x73; 0x30;  (* LEA (% rsi) (%% (rbx,48)) *)
  0x48; 0x8d; 0x93; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rbx,144)) *)
  0xe8; 0x8c; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2188)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x1a; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1306)) *)
  0x48; 0x8d; 0x7d; 0x60;  (* LEA (% rdi) (%% (rbp,96)) *)
  0x48; 0x8d; 0xb3; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rbx,192)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0xe1; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 225)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0xf4; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1268)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0xb6; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 182)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0xe8; 0x3e; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2366)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x8f; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 143)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x79; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 121)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x84; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2180)) *)
  0x48; 0x8d; 0x7d; 0x00;  (* LEA (% rdi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x6f; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2159)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x75; 0x00;  (* LEA (% rsi) (%% (rbp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x5a; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2138)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x14; 0x24;  (* LEA (% rdx) (%% (rsp,0)) *)
  0xe8; 0x20; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 32)) *)
  0x48; 0x8d; 0x7d; 0x30;  (* LEA (% rdi) (%% (rbp,48)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x90; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1936)) *)
  0x48; 0x81; 0xc4; 0x58; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 344)) *)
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
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x4c; 0x0f; 0xa4; 0xc3; 0x20;
                           (* SHLD (% rbx) (% r8) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xd1;        (* MOV (% rcx) (% r10) *)
  0x4c; 0x0f; 0xa4; 0xc9; 0x20;
                           (* SHLD (% rcx) (% r9) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xd2; 0x20;
                           (* SHLD (% rdx) (% r10) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe5;        (* MOV (% rbp) (% r12) *)
  0x4c; 0x0f; 0xa4; 0xdd; 0x20;
                           (* SHLD (% rbp) (% r11) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xee;        (* MOV (% rsi) (% r13) *)
  0x4c; 0x0f; 0xa4; 0xe6; 0x20;
                           (* SHLD (% rsi) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xee;        (* MOV (% r14) (% r13) *)
  0x49; 0xc1; 0xee; 0x20;  (* SHR (% r14) (Imm8 (word 32)) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x49; 0x29; 0xc7;        (* SUB (% r15) (% rax) *)
  0x48; 0x19; 0xd8;        (* SBB (% rax) (% rbx) *)
  0x48; 0x19; 0xcb;        (* SBB (% rbx) (% rcx) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x19; 0xea;        (* SBB (% rdx) (% rbp) *)
  0x48; 0x19; 0xf5;        (* SBB (% rbp) (% rsi) *)
  0x4c; 0x19; 0xf6;        (* SBB (% rsi) (% r14) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x3c; 0x24;  (* ADD (% r15) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x13; 0x44; 0x24; 0x08;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x13; 0x5c; 0x24; 0x10;
                           (* ADC (% rbx) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x13; 0x4c; 0x24; 0x18;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x13; 0x54; 0x24; 0x20;
                           (* ADC (% rdx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x83; 0xd6; 0x01;  (* ADC (% rsi) (Imm8 (word 1)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc7;        (* ADD (% r15) (% r8) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4c; 0x11; 0xed;        (* ADC (% rbp) (% r13) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x4c; 0x11; 0xc9;        (* ADC (% rcx) (% r9) *)
  0x4c; 0x11; 0xd2;        (* ADC (% rdx) (% r10) *)
  0x4c; 0x11; 0xdd;        (* ADC (% rbp) (% r11) *)
  0x4c; 0x11; 0xe6;        (* ADC (% rsi) (% r12) *)
  0x4d; 0x11; 0xee;        (* ADC (% r14) (% r13) *)
  0x41; 0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r8d) (Imm32 (word 0)) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x49; 0x89; 0xf1;        (* MOV (% r9) (% rsi) *)
  0x49; 0xc1; 0xe1; 0x20;  (* SHL (% r9) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xf2;        (* MOV (% r10) (% r14) *)
  0x49; 0x0f; 0xa4; 0xf2; 0x20;
                           (* SHLD (% r10) (% rsi) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xc3;        (* MOV (% r11) (% r8) *)
  0x4d; 0x0f; 0xa4; 0xf3; 0x20;
                           (* SHLD (% r11) (% r14) (Imm8 (word 32)) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x4d; 0x29; 0xcc;        (* SUB (% r12) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x4d; 0x19; 0xda;        (* SBB (% r10) (% r11) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x49; 0x01; 0xf4;        (* ADD (% r12) (% rsi) *)
  0x4d; 0x11; 0xf1;        (* ADC (% r9) (% r14) *)
  0x4d; 0x11; 0xc2;        (* ADC (% r10) (% r8) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x01; 0xf2;        (* ADD (% r10) (% rsi) *)
  0x4d; 0x11; 0xf3;        (* ADC (% r11) (% r14) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xe7;        (* ADD (% r15) (% r12) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x4c; 0x11; 0xc2;        (* ADC (% rdx) (% r8) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x41; 0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r13d) (Imm32 (word 0)) *)
  0x49; 0x83; 0xd5; 0xff;  (* ADC (% r13) (Imm8 (word 255)) *)
  0x49; 0xb9; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584321)) *)
  0x4d; 0x21; 0xe9;        (* AND (% r9) (% r13) *)
  0x45; 0x89; 0xea;        (* MOV (% r10d) (% r13d) *)
  0x4d; 0x89; 0xeb;        (* MOV (% r11) (% r13) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x4d; 0x29; 0xcf;        (* SUB (% r15) (% r9) *)
  0x4c; 0x19; 0xd0;        (* SBB (% rax) (% r10) *)
  0x4c; 0x19; 0xdb;        (* SBB (% rbx) (% r11) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x3f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r15) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x89; 0x5f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rcx) *)
  0x48; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rdx) *)
  0x48; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rbp) *)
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
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x4c; 0x0f; 0xa4; 0xc3; 0x20;
                           (* SHLD (% rbx) (% r8) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xd1;        (* MOV (% rcx) (% r10) *)
  0x4c; 0x0f; 0xa4; 0xc9; 0x20;
                           (* SHLD (% rcx) (% r9) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xd2; 0x20;
                           (* SHLD (% rdx) (% r10) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe5;        (* MOV (% rbp) (% r12) *)
  0x4c; 0x0f; 0xa4; 0xdd; 0x20;
                           (* SHLD (% rbp) (% r11) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xee;        (* MOV (% rsi) (% r13) *)
  0x4c; 0x0f; 0xa4; 0xe6; 0x20;
                           (* SHLD (% rsi) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xee;        (* MOV (% r14) (% r13) *)
  0x49; 0xc1; 0xee; 0x20;  (* SHR (% r14) (Imm8 (word 32)) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x49; 0x29; 0xc7;        (* SUB (% r15) (% rax) *)
  0x48; 0x19; 0xd8;        (* SBB (% rax) (% rbx) *)
  0x48; 0x19; 0xcb;        (* SBB (% rbx) (% rcx) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x19; 0xea;        (* SBB (% rdx) (% rbp) *)
  0x48; 0x19; 0xf5;        (* SBB (% rbp) (% rsi) *)
  0x4c; 0x19; 0xf6;        (* SBB (% rsi) (% r14) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x3c; 0x24;  (* ADD (% r15) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x13; 0x44; 0x24; 0x08;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x13; 0x5c; 0x24; 0x10;
                           (* ADC (% rbx) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x13; 0x4c; 0x24; 0x18;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x13; 0x54; 0x24; 0x20;
                           (* ADC (% rdx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x83; 0xd6; 0x01;  (* ADC (% rsi) (Imm8 (word 1)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc7;        (* ADD (% r15) (% r8) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4c; 0x11; 0xed;        (* ADC (% rbp) (% r13) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x4c; 0x11; 0xc9;        (* ADC (% rcx) (% r9) *)
  0x4c; 0x11; 0xd2;        (* ADC (% rdx) (% r10) *)
  0x4c; 0x11; 0xdd;        (* ADC (% rbp) (% r11) *)
  0x4c; 0x11; 0xe6;        (* ADC (% rsi) (% r12) *)
  0x4d; 0x11; 0xee;        (* ADC (% r14) (% r13) *)
  0x41; 0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r8d) (Imm32 (word 0)) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x49; 0x89; 0xf1;        (* MOV (% r9) (% rsi) *)
  0x49; 0xc1; 0xe1; 0x20;  (* SHL (% r9) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xf2;        (* MOV (% r10) (% r14) *)
  0x49; 0x0f; 0xa4; 0xf2; 0x20;
                           (* SHLD (% r10) (% rsi) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xc3;        (* MOV (% r11) (% r8) *)
  0x4d; 0x0f; 0xa4; 0xf3; 0x20;
                           (* SHLD (% r11) (% r14) (Imm8 (word 32)) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x4d; 0x29; 0xcc;        (* SUB (% r12) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x4d; 0x19; 0xda;        (* SBB (% r10) (% r11) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x49; 0x01; 0xf4;        (* ADD (% r12) (% rsi) *)
  0x4d; 0x11; 0xf1;        (* ADC (% r9) (% r14) *)
  0x4d; 0x11; 0xc2;        (* ADC (% r10) (% r8) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x01; 0xf2;        (* ADD (% r10) (% rsi) *)
  0x4d; 0x11; 0xf3;        (* ADC (% r11) (% r14) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xe7;        (* ADD (% r15) (% r12) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x4c; 0x11; 0xc2;        (* ADC (% rdx) (% r8) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x41; 0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r13d) (Imm32 (word 0)) *)
  0x49; 0x83; 0xd5; 0xff;  (* ADC (% r13) (Imm8 (word 255)) *)
  0x49; 0xb9; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584321)) *)
  0x4d; 0x21; 0xe9;        (* AND (% r9) (% r13) *)
  0x45; 0x89; 0xea;        (* MOV (% r10d) (% r13d) *)
  0x4d; 0x89; 0xeb;        (* MOV (% r11) (% r13) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x4d; 0x29; 0xcf;        (* SUB (% r15) (% r9) *)
  0x4c; 0x19; 0xd0;        (* SBB (% rax) (% r10) *)
  0x4c; 0x19; 0xdb;        (* SBB (% rbx) (% r11) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x3f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r15) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x89; 0x5f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rcx) *)
  0x48; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rdx) *)
  0x48; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rbp) *)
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
  0x48; 0x19; 0xf6;        (* SBB (% rsi) (% rsi) *)
  0x48; 0xba; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 4294967295)) *)
  0x48; 0x29; 0xc2;        (* SUB (% rdx) (% rax) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x19; 0xc8;        (* SBB (% rax) (% rcx) *)
  0x48; 0xc7; 0xc1; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm32 (word 4294967294)) *)
  0x4c; 0x19; 0xc1;        (* SBB (% rcx) (% r8) *)
  0x49; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xc8;        (* SBB (% r8) (% r9) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x49; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm32 (word 4294967295)) *)
  0x4d; 0x19; 0xda;        (* SBB (% r10) (% r11) *)
  0x48; 0x83; 0xde; 0x00;  (* SBB (% rsi) (Imm8 (word 0)) *)
  0x41; 0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11d) (Imm32 (word 4294967295)) *)
  0x49; 0x21; 0xf3;        (* AND (% r11) (% rsi) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x4c; 0x29; 0xde;        (* SUB (% rsi) (% r11) *)
  0x48; 0x29; 0xf2;        (* SUB (% rdx) (% rsi) *)
  0x48; 0x89; 0x17;        (* MOV (Memop Quadword (%% (rdi,0))) (% rdx) *)
  0x4c; 0x19; 0xd8;        (* SBB (% rax) (% r11) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0x49; 0x21; 0xf3;        (* AND (% r11) (% rsi) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x4c; 0x19; 0xd9;        (* SBB (% rcx) (% r11) *)
  0x48; 0x89; 0x4f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rcx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x57; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r10) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xa0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 160)) *)
  0x48; 0x89; 0x4c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rcx) *)
  0x4c; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r8) *)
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
  0x4c; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r13) *)
  0x48; 0x8b; 0x74; 0x24; 0x60;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x68;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r8) *)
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
  0x4c; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r9) *)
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
  0x4c; 0x89; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r10) *)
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
  0x4c; 0x89; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r11) *)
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
  0x4c; 0x89; 0xa4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r12) *)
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
  0x4c; 0x89; 0xac; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r13) *)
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
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x03; 0x44; 0x24; 0x70;
                           (* ADD (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x13; 0x44; 0x24; 0x78;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x13; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x13; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x13; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x13; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x4c; 0x13; 0x44; 0x24; 0x30;
                           (* ADC (% r8) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x38;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x13; 0x54; 0x24; 0x40;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x13; 0x5c; 0x24; 0x48;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x13; 0x64; 0x24; 0x50;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x13; 0x6c; 0x24; 0x58;
                           (* ADC (% r13) (Memop Quadword (%% (rsp,88))) *)
  0x4d; 0x19; 0xf6;        (* SBB (% r14) (% r14) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744065119617025)) *)
  0x4c; 0x21; 0xf0;        (* AND (% rax) (% r14) *)
  0x48; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 8589934592)) *)
  0x4c; 0x21; 0xf3;        (* AND (% rbx) (% r14) *)
  0x48; 0xbd; 0x00; 0x00; 0x00; 0x00; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm64 (word 18446744065119617024)) *)
  0x4c; 0x21; 0xf5;        (* AND (% rbp) (% r14) *)
  0x49; 0xbf; 0x00; 0x00; 0x00; 0x00; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% r15) (Imm64 (word 8589934592)) *)
  0x4d; 0x21; 0xf7;        (* AND (% r15) (% r14) *)
  0x41; 0x83; 0xe6; 0x01;  (* AND (% r14d) (Imm8 (word 1)) *)
  0x48; 0x01; 0x04; 0x24;  (* ADD (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x11; 0x5c; 0x24; 0x08;
                           (* ADC (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0x48; 0x11; 0x6c; 0x24; 0x10;
                           (* ADC (Memop Quadword (%% (rsp,16))) (% rbp) *)
  0x4c; 0x11; 0x7c; 0x24; 0x18;
                           (* ADC (Memop Quadword (%% (rsp,24))) (% r15) *)
  0x4c; 0x11; 0x74; 0x24; 0x20;
                           (* ADC (Memop Quadword (%% (rsp,32))) (% r14) *)
  0x48; 0x83; 0x54; 0x24; 0x28; 0x00;
                           (* ADC (Memop Quadword (%% (rsp,40))) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x4c; 0x0f; 0xa4; 0xc3; 0x20;
                           (* SHLD (% rbx) (% r8) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xd1;        (* MOV (% rcx) (% r10) *)
  0x4c; 0x0f; 0xa4; 0xc9; 0x20;
                           (* SHLD (% rcx) (% r9) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xd2; 0x20;
                           (* SHLD (% rdx) (% r10) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe5;        (* MOV (% rbp) (% r12) *)
  0x4c; 0x0f; 0xa4; 0xdd; 0x20;
                           (* SHLD (% rbp) (% r11) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xee;        (* MOV (% rsi) (% r13) *)
  0x4c; 0x0f; 0xa4; 0xe6; 0x20;
                           (* SHLD (% rsi) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xee;        (* MOV (% r14) (% r13) *)
  0x49; 0xc1; 0xee; 0x20;  (* SHR (% r14) (Imm8 (word 32)) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x49; 0x29; 0xc7;        (* SUB (% r15) (% rax) *)
  0x48; 0x19; 0xd8;        (* SBB (% rax) (% rbx) *)
  0x48; 0x19; 0xcb;        (* SBB (% rbx) (% rcx) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x19; 0xea;        (* SBB (% rdx) (% rbp) *)
  0x48; 0x19; 0xf5;        (* SBB (% rbp) (% rsi) *)
  0x4c; 0x19; 0xf6;        (* SBB (% rsi) (% r14) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x3c; 0x24;  (* ADD (% r15) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x13; 0x44; 0x24; 0x08;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x13; 0x5c; 0x24; 0x10;
                           (* ADC (% rbx) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x13; 0x4c; 0x24; 0x18;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x13; 0x54; 0x24; 0x20;
                           (* ADC (% rdx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x83; 0xd6; 0x01;  (* ADC (% rsi) (Imm8 (word 1)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc7;        (* ADD (% r15) (% r8) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4c; 0x11; 0xed;        (* ADC (% rbp) (% r13) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x4c; 0x11; 0xc9;        (* ADC (% rcx) (% r9) *)
  0x4c; 0x11; 0xd2;        (* ADC (% rdx) (% r10) *)
  0x4c; 0x11; 0xdd;        (* ADC (% rbp) (% r11) *)
  0x4c; 0x11; 0xe6;        (* ADC (% rsi) (% r12) *)
  0x4d; 0x11; 0xee;        (* ADC (% r14) (% r13) *)
  0x41; 0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r8d) (Imm32 (word 0)) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x49; 0x89; 0xf1;        (* MOV (% r9) (% rsi) *)
  0x49; 0xc1; 0xe1; 0x20;  (* SHL (% r9) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xf2;        (* MOV (% r10) (% r14) *)
  0x49; 0x0f; 0xa4; 0xf2; 0x20;
                           (* SHLD (% r10) (% rsi) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xc3;        (* MOV (% r11) (% r8) *)
  0x4d; 0x0f; 0xa4; 0xf3; 0x20;
                           (* SHLD (% r11) (% r14) (Imm8 (word 32)) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x4d; 0x29; 0xcc;        (* SUB (% r12) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x4d; 0x19; 0xda;        (* SBB (% r10) (% r11) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x49; 0x01; 0xf4;        (* ADD (% r12) (% rsi) *)
  0x4d; 0x11; 0xf1;        (* ADC (% r9) (% r14) *)
  0x4d; 0x11; 0xc2;        (* ADC (% r10) (% r8) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x01; 0xf2;        (* ADD (% r10) (% rsi) *)
  0x4d; 0x11; 0xf3;        (* ADC (% r11) (% r14) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xe7;        (* ADD (% r15) (% r12) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x4c; 0x11; 0xc2;        (* ADC (% rdx) (% r8) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x41; 0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r13d) (Imm32 (word 0)) *)
  0x49; 0x83; 0xd5; 0xff;  (* ADC (% r13) (Imm8 (word 255)) *)
  0x49; 0xb9; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584321)) *)
  0x4d; 0x21; 0xe9;        (* AND (% r9) (% r13) *)
  0x45; 0x89; 0xea;        (* MOV (% r10d) (% r13d) *)
  0x4d; 0x89; 0xeb;        (* MOV (% r11) (% r13) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x4d; 0x29; 0xcf;        (* SUB (% r15) (% r9) *)
  0x4c; 0x19; 0xd0;        (* SBB (% rax) (% r10) *)
  0x4c; 0x19; 0xdb;        (* SBB (% rbx) (% r11) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x3f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r15) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x89; 0x5f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rcx) *)
  0x48; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rdx) *)
  0x48; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rbp) *)
  0x48; 0x81; 0xc4; 0xa0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 160)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
]];;

let p384_jscalarmulbase_mc,
    (p384_jscalarmulbase_table_data::_) =
  define_assert_relocs_from_elf "p384_jscalarmulbase_mc"
    "x86/p384/p384_jscalarmulbase.o"
    (fun b ADDR -> p384_jscalarmulbase_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p384_jscalarmulbase_tmc =
  define_trimmed "p384_jscalarmulbase_tmc" p384_jscalarmulbase_mc;;

let P384_JSCALARMULBASE_EXEC = X86_MK_EXEC_RULE p384_jscalarmulbase_tmc;;

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_jscalarmulbase_table_data <=>
   read (memory :> bytes(tab,49392)) s =
   num_of_bytelist p384_jscalarmulbase_table_data`,
  HMB_BYTES_LOADED_TAC p384_jscalarmulbase_table_data);;

(* ------------------------------------------------------------------------- *)
(* of the object (0x40d of the trimmed code) to the end, which has no        *)
(* relocations. c4_rel_<r> is the offset of routine r in the blob, c4_off_r  *)
(* and c4_len_r its offset in the object text and its length.                *)
(* ------------------------------------------------------------------------- *)

let c4_off_digits = 1041 and c4_len_digits = 687 and c4_rel_digits = 0;;
let c4_off_lookup = 1728 and c4_len_lookup = 318 and c4_rel_lookup = 687;;
let c4_off_transpose = 2046 and c4_len_transpose = 1066 and c4_rel_transpose = 1005;;
let c4_off_begin = 3112 and c4_len_begin = 687 and c4_rel_begin = 2071;;
let c4_off_column = 3799 and c4_len_column = 1775 and c4_rel_column = 2758;;
let c4_off_last = 5574 and c4_len_last = 355 and c4_rel_last = 4533;;
let c4_off_mul = 5929 and c4_len_mul = 1061 and c4_rel_mul = 4888;;
let c4_off_sqr = 6990 and c4_len_sqr = 865 and c4_rel_sqr = 5949;;
let c4_off_add = 7855 and c4_len_add = 158 and c4_rel_add = 6814;;
let c4_off_sub = 8013 and c4_len_sub = 117 and c4_rel_sub = 6972;;
let c4_off_half = 8130 and c4_len_half = 124 and c4_rel_half = 7089;;
let c4_off_nadd = 8254 and c4_len_nadd = 187 and c4_rel_nadd = 7213;;
let c4_off_dot = 8441 and c4_len_dot = 2073 and c4_rel_dot = 7400;;
let c4_blob0 = 1041 and c4_textsize = 10514 and c4_main_ret = 1040;;

let c4_text,_,_ =
  load_elf_x86 (load_file "x86/p384/p384_jscalarmulbase.o");;

let c4_sub name off len =
  define_word_list name (term_of_bytes (Bytes.sub c4_text off len));;

let p384_jscalarmulbase_routines_mc =
  c4_sub "p384_jscalarmulbase_routines_mc" c4_blob0 (c4_textsize - c4_blob0);;

let P384_JSCALARMULBASE_ROUTINES_EXEC =
  X86_MK_EXEC_RULE p384_jscalarmulbase_routines_mc;;

let p384_jscalarmulbase_nadd_mc =
  c4_sub "p384_jscalarmulbase_nadd_mc" c4_off_nadd c4_len_nadd;;

let P384_JSCALARMULBASE_NADD_EXEC =
  X86_MK_CORE_EXEC_RULE p384_jscalarmulbase_nadd_mc;;

let p384_jscalarmulbase_dot_mc =
  c4_sub "p384_jscalarmulbase_dot_mc" c4_off_dot c4_len_dot;;

let P384_JSCALARMULBASE_DOT_EXEC =
  X86_MK_CORE_EXEC_RULE p384_jscalarmulbase_dot_mc;;

(* ------------------------------------------------------------------------- *)
(* The local routine nadd: z = p_384 - (x + y) if x + y <= p_384, else        *)
(* 2 * p_384 - (x + y), for x, y < p_384 (so 0 <= z <= p_384). The core from  *)
(* the entry to the ret, then the subroutine form.                           *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmulbase_nadd_goal = `!z x y m n pc.
        nonoverlapping (word pc,187) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (BUTLAST p384_jscalarmulbase_nadd_mc) /\
                  read RIP s = word pc /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = word (pc + 186) /\
                  (m < p_384 /\ n < p_384
                   ==> &(bignum_from_memory (z,6) s) =
                       p384_comb_nadd (&m) (&n)))
          (MAYCHANGE [RIP; RSI; RAX; RDX; RCX; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,6)])`;;
let P384_JSCALARMULBASE_NADD_CORE = time prove
 (p384_jscalarmulbase_nadd_goal,
    MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "m_" `read (memory :> bytes (x,8 * 6)) s0` THEN
  BIGNUM_DIGITIZE_TAC "n_" `read (memory :> bytes (y,8 * 6)) s0` THEN
  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_NADD_EXEC [2;4;6;8;10;12] (1--12) THEN
  X86_STEPS_TAC P384_JSCALARMULBASE_NADD_EXEC [13] THEN
  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_NADD_EXEC [15;17;19;21;23;25] (14--25) THEN
  X86_STEPS_TAC P384_JSCALARMULBASE_NADD_EXEC [26] THEN
  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_NADD_EXEC [31;33;38;40;42;44] (27--45) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s45" THEN
  SUBGOAL_THEN `p_384 < 2 EXP 384` ASSUME_TAC THENL
   [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `p384_comb_nadd (&m) (&n) =
    &(if m + n <= p_384 then p_384 - (m + n) else 2 * p_384 - (m + n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[p384_comb_nadd; INT_OF_NUM_ADD; INT_OF_NUM_LE;
                INT_OF_NUM_MUL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POS];
    BOUNDER_TAC[];
    REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN COND_CASES_TAC THEN
    ASM_ARITH_TAC;
    REAL_INTEGER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(carry_s12 /\ carry_s25) /\
    (m + n <= p_384 <=> ~carry_s12 /\ ~carry_s25)`
  MP_TAC THENL
   [ABBREV_TAC
     `s = bignum_of_wordlist
           [sum_s2; sum_s4; sum_s6; sum_s8; sum_s10; sum_s12]` THEN
    SUBGOAL_THEN `&2 pow 384 * &(bitval carry_s12) + &s:real = &m + &n`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n"; "s"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `d = bignum_of_wordlist
           [sum_s15; sum_s17; sum_s19; sum_s21; sum_s23; sum_s25]` THEN
    SUBGOAL_THEN `&d:real = &p_384 - &s + &2 pow 384 * &(bitval carry_s25)`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["d"; "s"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `s < 2 EXP 384 /\ d < 2 EXP 384` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["s"; "d"] THEN CONJ_TAC THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`&2 pow 384 * &(bitval carry_s12) + &s:real = &m + &n`;
      `&d:real = &p_384 - &s + &2 pow 384 * &(bitval carry_s25)`;
      `m < p_384`; `n < p_384`; `s < 2 EXP 384`; `d < 2 EXP 384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    MAP_EVERY BOOL_CASES_TAC [`carry_s12:bool`; `carry_s25:bool`] THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  MAP_EVERY BOOL_CASES_TAC [`carry_s12:bool`; `carry_s25:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  DISCH_THEN(ASSUME_TAC o end_itlist CONJ o CONJUNCTS) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE;
               ARITH_RULE `m < p /\ n < p ==> m + n <= 2 * p`] THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
  FIRST_X_ASSUM(fun th ->
    if length(conjuncts(concl th)) > 10 then REWRITE_TAC[th] else NO_TAC) THEN
  REWRITE_TAC[BITVAL_CLAUSES; WORD_BITVAL_EQ_0; WORD_NEG_EQ_0] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  REAL_INTEGER_TAC);;
let P384_JSCALARMULBASE_NADD_CALL = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (word pc,LENGTH p384_jscalarmulbase_nadd_mc) (z,8 * 6) /\
        nonoverlapping (stackpointer,8) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmulbase_nadd_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (m < p_384 /\ n < p_384
                   ==> &(bignum_from_memory (z,6) s) =
                       p384_comb_nadd (&m) (&n)))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,6)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC p384_jscalarmulbase_nadd_mc
    P384_JSCALARMULBASE_NADD_CORE);;

(* ------------------------------------------------------------------------- *)
(* The local routine dot: z = (a * b + c * d) MOD p_384 for a, b, c, d       *)
(* < 2^384, with one reduction. The core, from just after the frame setup    *)
(* (the pushes and sub rsp, 160) to just after the stores of the result,    *)
(* then the subroutine form. The reduction is that of bignum_mul_p384        *)
(* (P384_REDUCE_TAC).                                                        *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmulbase_dot_goal = `!z x y u v a b c d pc stackpointer.
        ALL (nonoverlapping (stackpointer,160))
            [(word pc,2073); (x,8 * 6); (y,8 * 6); (u,8 * 6); (v,8 * 6);
             (z,8 * 6)] /\
        nonoverlapping (word pc,2073) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST p384_jscalarmulbase_dot_mc) /\
                  read RIP s = word(pc + 17) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y; u; v] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b /\
                  bignum_from_memory (u,6) s = c /\
                  bignum_from_memory (v,6) s = d)
             (\s. read RIP s = word (pc + 2055) /\
                  bignum_from_memory (z,6) s = (a * b + c * d) MOD p_384)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(stackpointer,160)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let P384_JSCALARMULBASE_DOT_CORE = time prove
 (p384_jscalarmulbase_dot_goal,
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

  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_DOT_EXEC (4--128) (1--128) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN

  SUBGOAL_THEN
   `a * b =
    bignum_of_wordlist
     [mullo_s6; sum_s22; sum_s44; sum_s66; sum_s88; sum_s110;
      sum_s114; sum_s117; sum_s120; sum_s123; sum_s126; sum_s128]`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  X86_STEPS_TAC P384_JSCALARMULBASE_DOT_EXEC (129--136) THEN
  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_DOT_EXEC (137--261) (137--261) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN

  SUBGOAL_THEN
   `c * d =
    bignum_of_wordlist
     [mullo_s139; sum_s155; sum_s177; sum_s199; sum_s221; sum_s243;
      sum_s247; sum_s250; sum_s253; sum_s256; sum_s259; sum_s261]`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "d"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_DOT_EXEC
   [263;266;269;272;275;278;280;281;282;283;284;285] (262--285) THEN

  ABBREV_TAC
   `dsl = bignum_of_wordlist
         [sum_s263; sum_s266; sum_s269; sum_s272; sum_s275; sum_s278;
          sum_s280; sum_s281; sum_s282; sum_s283; sum_s284; sum_s285]` THEN
  SUBGOAL_THEN `a * b + c * d = dsl + 2 EXP 768 * bitval carry_s285`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "dsl" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  X86_STEPS_TAC P384_JSCALARMULBASE_DOT_EXEC (286--295) THEN
  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_DOT_EXEC (296--307) (296--307) THEN

  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s296; sum_s297; sum_s298; sum_s299; sum_s300; sum_s301;
        sum_s302; sum_s303; sum_s304; sum_s305; sum_s306; sum_s307]) +
    &2 pow 768 * &(bitval carry_s307):real =
    &dsl + &(bitval carry_s285) *
         &(bignum_of_wordlist
          [word 0xfffffffe00000001; word 0x200000000; word 0xfffffffe00000000;
           word 0x200000000; word 1; word 0])`
  ASSUME_TAC THENL
   [EXPAND_TAC "dsl" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    BOOL_CASES_TAC `carry_s285:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  ABBREV_TAC
   `dsl2 = bignum_of_wordlist
          [sum_s296; sum_s297; sum_s298; sum_s299; sum_s300; sum_s301;
           sum_s302; sum_s303; sum_s304; sum_s305; sum_s306; sum_s307]` THEN

  SUBGOAL_THEN
   `(bignum_of_wordlist
       [mullo_s6; sum_s22; sum_s44; sum_s66; sum_s88; sum_s110;
        sum_s114; sum_s117; sum_s120; sum_s123; sum_s126; sum_s128] +
     bignum_of_wordlist
       [mullo_s139; sum_s155; sum_s177; sum_s199; sum_s221; sum_s243;
        sum_s247; sum_s250; sum_s253; sum_s256; sum_s259; sum_s261]) MOD p_384 = dsl2 MOD p_384`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `bignum_of_wordlist
       [mullo_s6; sum_s22; sum_s44; sum_s66; sum_s88; sum_s110;
        sum_s114; sum_s117; sum_s120; sum_s123; sum_s126; sum_s128] +
      bignum_of_wordlist
       [mullo_s139; sum_s155; sum_s177; sum_s199; sum_s221; sum_s243;
        sum_s247; sum_s250; sum_s253; sum_s256; sum_s259; sum_s261] = a * b + c * d`
    SUBST1_TAC THENL
     [MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
        if is_eq(concl th) && lhs(concl th) = t then REWRITE_TAC[th]
        else NO_TAC)) [`a * b`; `c * d`];
      ALL_TAC] THEN
    SUBGOAL_THEN `a < 2 EXP 384 /\ b < 2 EXP 384 /\
                  c < 2 EXP 384 /\ d < 2 EXP 384 /\
                  dsl < 2 EXP 768 /\ dsl2 < 2 EXP 768`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "d"; "dsl"; "dsl2"] THEN
      REPEAT CONJ_TAC THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `a * b + c * d <= 2 * (2 EXP 384 - 1) EXP 2` MP_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `x <= e /\ y <= e ==> x + y <= 2 * e`) THEN
      REWRITE_TAC[EXP_2] THEN CONJ_TAC THEN MATCH_MP_TAC LE_MULT2 THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `a * b + c * d`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      type_of(lhand(concl th)) = `:real` && free_in `dsl2:num` (concl th))) THEN
    MAP_EVERY UNDISCH_TAC [`dsl < 2 EXP 768`; `dsl2 < 2 EXP 768`] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    MAP_EVERY BOOL_CASES_TAC [`carry_s285:bool`; `carry_s307:bool`] THEN
    REWRITE_TAC[BITVAL_CLAUSES; REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    FIRST
     [ASM_ARITH_TAC;
      SUBGOAL_THEN `a * b + c * d = dsl2` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REFL_TAC];
      SUBGOAL_THEN `a * b + c * d = (2 EXP 385 - p_384) * p_384 + dsl2`
      SUBST1_TAC THENL
       [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
        REWRITE_TAC[MOD_MULT_ADD]]];
    ALL_TAC] THEN

  EXPAND_TAC "dsl2" THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    free_in `dsl:num` (concl th) || free_in `dsl2:num` (concl th)))) THEN
  P384_REDUCE_TAC P384_JSCALARMULBASE_DOT_EXEC 307
   [`sum_s296:int64`; `sum_s297:int64`; `sum_s298:int64`;
    `sum_s299:int64`; `sum_s300:int64`; `sum_s301:int64`]
   [`sum_s302:int64`; `sum_s303:int64`; `sum_s304:int64`;
    `sum_s305:int64`; `sum_s306:int64`; `sum_s307:int64`]);;

let P384_JSCALARMULBASE_DOT_CALL = time prove
 (`!z x y u v a b c d pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 208),216))
            [(word pc,LENGTH p384_jscalarmulbase_dot_mc);
             (x,8 * 6); (y,8 * 6); (u,8 * 6); (v,8 * 6)] /\
        ALL (nonoverlapping (z,8 * 6))
            [(word pc,LENGTH p384_jscalarmulbase_dot_mc);
             (word_sub stackpointer (word 208),216)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p384_jscalarmulbase_dot_mc /\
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
                         memory :> bytes(word_sub stackpointer (word 208),208)])`,
  X86_PROMOTE_RETURN_STACK_TAC p384_jscalarmulbase_dot_mc
    P384_JSCALARMULBASE_DOT_CORE
    `[RBX; RBP; R12; R13; R14; R15]` 208);;

(* ------------------------------------------------------------------------- *)
(* The calls of the local field operations in the column routines (begin,    *)
(* column, last): each is a few lea/mov instructions and a call, then the    *)
(* callee's theorem (X86_SUBROUTINE_SIM_TAC), then the output slot is named, *)
(* and its node fact (&v = p384_comb_<op> args, in the form COMB_LET_MATCH   *)
(* uses) and its bound v < p_384 are added.                                  *)
(* ------------------------------------------------------------------------- *)

(* Sharpened (SIMD-free frame) subroutine theorems of the callees. *)

let C4_SHARP_STACK noibtth (tmc,coreth,stk) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_STACK_TAC tmc coreth
      `[RBX; RBP; R12; R13; R14; R15]` stk);;

let C4_SHARP_NOSTACK noibtth (tmc,coreth) =
  X86_SIMD_SHARPEN_RULE noibtth (X86_PROMOTE_RETURN_NOSTACK_TAC tmc coreth);;

let C4_MUL_TH = C4_SHARP_STACK BIGNUM_MUL_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_mul_p384_tmc, BIGNUM_MUL_P384_CORRECT, 96);;
let C4_SQR_TH = C4_SHARP_STACK BIGNUM_SQR_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_sqr_p384_tmc, BIGNUM_SQR_P384_CORRECT, 96);;
let C4_ADD_TH = C4_SHARP_NOSTACK BIGNUM_ADD_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_add_p384_tmc, BIGNUM_ADD_P384_CORRECT);;
let C4_SUB_TH = C4_SHARP_NOSTACK BIGNUM_SUB_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_sub_p384_tmc, BIGNUM_SUB_P384_CORRECT);;
let C4_HALF_TH = C4_SHARP_NOSTACK BIGNUM_HALF_P384_NOIBT_SUBROUTINE_CORRECT
  (bignum_half_p384_tmc, BIGNUM_HALF_P384_CORRECT);;
let C4_NADD_TH = C4_SHARP_NOSTACK P384_JSCALARMULBASE_NADD_CALL
  (p384_jscalarmulbase_nadd_mc, P384_JSCALARMULBASE_NADD_CORE);;
let C4_DOT_TH = C4_SHARP_STACK P384_JSCALARMULBASE_DOT_CALL
  (p384_jscalarmulbase_dot_mc, P384_JSCALARMULBASE_DOT_CORE, 208);;

(* For each operation: the callee offset in the routines blob, its trimmed
   code, its theorem and the number of argument registers set up. *)

let c4_callee op =
  match op with
    "mul" -> c4_rel_mul,bignum_mul_p384_tmc,C4_MUL_TH,3
  | "sqr" -> c4_rel_sqr,bignum_sqr_p384_tmc,C4_SQR_TH,2
  | "add" -> c4_rel_add,bignum_add_p384_tmc,C4_ADD_TH,3
  | "sub" -> c4_rel_sub,bignum_sub_p384_tmc,C4_SUB_TH,3
  | "half" -> c4_rel_half,bignum_half_p384_tmc,C4_HALF_TH,2
  | "nadd" -> c4_rel_nadd,p384_jscalarmulbase_nadd_mc,C4_NADD_TH,3
  | "dot" -> c4_rel_dot,p384_jscalarmulbase_dot_mc,C4_DOT_TH,5
  | _ -> failwith "c4_callee";;

let c4_ilist op off =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  let rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                             r),`s:x86state`) in
  let mem r = subst [rd r,`a:int64`] `read(memory :> bytes(a,8 * 6)) s` in
  let tail = [pcoff; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] in
  match op with
    "mul" | "add" | "sub" | "nadd" ->
      [rd `RDI`; rd `RSI`; rd `RDX`; mem `RSI`; mem `RDX`] @ tail
  | "sqr" | "half" -> [rd `RDI`; rd `RSI`; mem `RSI`] @ tail
  | "dot" -> [rd `RDI`; rd `RSI`; rd `RDX`; rd `RCX`; rd `R8`;
              mem `RSI`; mem `RDX`; mem `RCX`; mem `R8`] @ tail
  | _ -> failwith "c4_ilist";;

(* The number of the current state, from the RIP assumption. *)

let c4_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* The node-fact lemmas. *)

let C4_INVERSE_MOD_2 =
  let lemma = prove
   (`inverse_mod p_384 2 = (p_384 + 1) DIV 2`,
    REWRITE_TAC[p_384] THEN CONV_TAC(LAND_CONV INVERSE_MOD_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV) in
  prove
   (`!n. (inverse_mod p_384 2 * n) MOD p_384 =
         (n * ((p_384 + 1) DIV 2)) MOD p_384`,
    GEN_TAC THEN REWRITE_TAC[lemma] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN REFL_TAC);;

let C4_MOD_P384_LT = prove
 (`!x. x MOD p_384 < p_384`,
  REWRITE_TAC[MOD_LT_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let C4_REM_P384_LT = prove
 (`!x v. &v = x rem &p_384 ==> v < p_384`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_REM THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV);;

let C4_NODE_RULE =
  let rewr = GEN_REWRITE_RULE (RAND_CONV o TOP_DEPTH_CONV)
   [GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
    GSYM INT_OF_NUM_POW]
  and fold = GEN_REWRITE_RULE (RAND_CONV o TRY_CONV)
   [GSYM p384_comb_mul; GSYM p384_comb_add; GSYM p384_comb_sqr;
    GSYM p384_comb_half; GSYM p384_comb_dot; GSYM p384_comb_sub] in
  fun th ->
    let l,r = dest_eq(concl th) in
    if type_of l = `:int` then fold th else
    let th1 = AP_TERM `(&):num->int` (CONV_RULE(RAND_CONV
                (TRY_CONV(REWR_CONV C4_INVERSE_MOD_2))) th) in
    fold(rewr th1);;

(* One call: the operation op at the current state n. *)

let C4_CALL_TAC exec routines_mc op vname (asl,w) =
  let n = c4_state_num (asl,w) in
  let off,submc,subth,nargs = c4_callee op in
  let m = n + nargs + 2 in
  let sv = mk_var("s"^string_of_int m,`:x86state`) in
  let is_res t =
    is_eq t &&
    let r = if is_comb(lhand t) && rator(lhand t) = `(&):num->int`
            then rand(lhand t) else lhand t in
    (match r with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                  Comb(Const("bytes",_),_))),s) -> s = sv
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
       then let nth = C4_NODE_RULE th in
            let bth =
              if op = "nadd" then TRUTH
              else if op = "sub" then MATCH_MP C4_REM_P384_LT th
              else REWRITE_RULE[GSYM th]
                    (SPEC (lhand(rand c)) C4_MOD_P384_LT) in
            ASSUME_TAC(GSYM nth) THEN ASSUME_TAC bth
       else failwith "C4_CALL_TAC: result")) (asl,w) in
  (X86_STEPS_TAC exec ((n+1)--(n+nargs+1)) THEN
   X86_SUBROUTINE_SIM_TAC (routines_mc,exec,off,submc,subth)
     (c4_ilist op off) m THEN
   ABBREV_RES_TAC) (asl,w);;

(* The bindings "x = p384_comb_sub y (&0)" of begin0, which the code omits:
   the node fact &y = p384_comb_sub (&y) (&0) from the bound y < p_384. *)

let C4_SUB_ZERO = prove
 (`!v. v < p_384 ==> &v = p384_comb_sub (&v) (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p384_comb_sub; INT_SUB_RZERO] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
  ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]);;

let C4_ALIAS_TAC vname =
  let v = mk_var(vname,`:num`) in
  let bnd = mk_comb(mk_comb(`(<):num->num->bool`,v),`p_384`) in
  FIRST_ASSUM(fun th ->
    if concl th = bnd then ASSUME_TAC(GSYM(MATCH_MP C4_SUB_ZERO th))
    else NO_TAC);;

type c4act = C4call of string * string | C4alias of string;;

let C4_ACTIONS_TAC exec mc acts =
  MAP_EVERY (fun a ->
    match a with
      C4call(op,v) -> C4_CALL_TAC exec mc op v
    | C4alias v -> C4_ALIAS_TAC v) acts;;

(* The node facts among the assumptions, for COMB_LET_MATCH. *)

let c4_node_facts asl =
  filter (fun th ->
    let c = concl th in
    is_eq c && type_of(lhand c) = `:int` &&
    (match strip_comb(lhand c) with
       Const(n,_),_ -> String.length n > 10 && String.sub n 0 10 = "p384_comb_"
     | _ -> false)) (map snd asl);;

(* The actions of the column routines, in code order: the calls of the
   field operations with the names given to their outputs, and the
   bindings of begin0 that the code omits (aliases). Generated with the
   code from the schedule of the let-chains. *)
let c4_actions_begin =
 [C4call("sub","b0_lB");
  C4call("sub","b0_LA");
  C4call("add","b0_X01_");
  C4call("add","b0_X23_");
  C4call("sub","b0_dd6");
  C4alias("b0_lB");
  C4call("mul","b0_W");
  C4call("mul","b0_mA");
  C4alias("b0_W");
  C4call("mul","b0_W2_");
  C4alias("b0_mA");
  C4call("mul","b0_mA2");
  C4alias("b0_W2_");
  C4call("mul","b0_W3_");
  C4alias("b0_W2_");
  C4call("mul","b0_tA");
  C4alias("b0_W2_");
  C4call("mul","b0_tB");
  C4call("sub","b1_eB");
  C4call("add","b1_sA0");
  C4call("add","b1_sB0");
  C4call("sub","b1_xA0");
  C4call("mul","b1_mB");
  C4call("sub","b1_xU");
  C4call("sub","b1_sA");
  C4call("sub","b1_sB");
  C4call("sub","b1_xAt");
  C4call("dot","b1_yU");
  C4call("sqr","b1_mB2");
  C4call("sub","b1_xB0");
  C4call("sub","b1_xV");
  C4call("sub","b1_xBt");
  C4call("dot","b1_yV")];;
let c4_frame_begin = 480;;
let c4_actions_column =
 [C4call("sub","s0_eA");
  C4call("sub","s0_eB");
  C4call("add","s0_sA0");
  C4call("add","s0_sB0");
  C4call("sub","s0_d0");
  C4call("sub","s0_d1");
  C4call("sub","s0_d");
  C4call("sub","s0_ee");
  C4call("add","s0_sU");
  C4call("add","s0_x01");
  C4call("add","s0_x23");
  C4call("add","s0_sY");
  C4call("mul","s0_g");
  C4call("mul","s0_Z");
  C4call("sub","s0_sA");
  C4call("sub","s0_sB");
  C4call("mul","s0_lA");
  C4call("mul","s0_lB");
  C4call("mul","s0_Q");
  C4call("mul","s0_mR");
  C4call("mul","s0_mA");
  C4call("mul","s0_mB");
  C4call("mul","s0_W'");
  C4call("sqr","s0_Q2_");
  C4call("half","s0_f0");
  C4call("mul","s0_f1");
  C4call("mul","s0_tR1");
  C4call("sqr","s0_W2_");
  C4call("sqr","s0_mA2");
  C4call("mul","s0_W3_");
  C4call("mul","s0_tA");
  C4call("mul","s0_tB");
  C4call("sub","s0_xA0");
  C4call("sub","s0_xA");
  C4call("sub","s0_xAt");
  C4call("sqr","s1_mB2");
  C4call("dot","s1_yA");
  C4call("sqr","s1_mR2");
  C4call("sub","s1_xB0");
  C4call("sub","s1_xR0");
  C4call("sub","s1_xB");
  C4call("sub","s1_xR");
  C4call("sub","s1_xBt");
  C4call("sub","s1_xRt");
  C4call("sub","s1_a");
  C4call("sub","s1_b");
  C4call("nadd","s1_nAR");
  C4call("nadd","s1_nBR");
  C4call("dot","s1_yB");
  C4call("dot","s1_yR");
  C4call("mul","s1_PP");
  C4call("sqr","s1_f1n");
  C4call("mul","s1_W'");
  C4call("sub","s1_dA");
  C4call("sub","s1_dB");
  C4call("mul","s1_mU");
  C4call("mul","s1_mV");
  C4call("mul","s1_n1");
  C4call("mul","s1_P3");
  C4call("dot","s1_xU");
  C4call("dot","s1_xV");
  C4call("sub","s1_nUn");
  C4call("sub","s1_nVn");
  C4call("dot","s1_yU");
  C4call("dot","s1_yV")];;
let c4_frame_column = 768;;
let c4_actions_last =
 [C4call("sub","l_d");
  C4call("sub","l_e");
  C4call("add","l_sU");
  C4call("add","l_sY");
  C4call("sqr","l_q");
  C4call("mul","l_ZZ");
  C4call("sqr","l_e2");
  C4call("mul","l_u");
  C4call("half","l_c");
  C4call("mul","l_t1");
  C4call("mul","l_oo");
  C4call("sub","l_X0_");
  C4call("sub","l_XX");
  C4call("sub","l_Xt");
  C4call("mul","l_Y0");
  C4call("add","l_YY")];;
let c4_frame_last = 344;;

(* ------------------------------------------------------------------------- *)
(* The column routines begin (column 11), column and last, on the routines   *)
(* blob. Each pushes rbx, rbp (and r12), allocates its frame of temporaries, *)
(* calls the local field operations and returns; the outputs are the         *)
(* let-chains of the comb (COMB_LET_MATCH on the node facts of the calls).   *)
(* The stack below the return address: the pushes, the frame and the        *)
(* deepest callee (dot: 216 bytes with its return address; mul, sqr: 104).   *)
(* ------------------------------------------------------------------------- *)

let c4_begin_depth = 24 + c4_frame_begin + 216;;
let c4_column_depth = 24 + c4_frame_column + 216;;
let c4_last_depth = 16 + c4_frame_last + 104;;

let c4_chain_subst depth off tm =
  subst [mk_small_numeral depth,`d:num`; mk_small_numeral (depth + 8),`d8:num`;
         mk_small_numeral off,`off:num`] tm;;

let p384_jscalarmulbase_last_goal = c4_chain_subst c4_last_depth c4_rel_last
 `!out st xU yU xV yV W pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (out,144);
          (st,240)] /\
     ALL (nonoverlapping (out,144))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (st,240)] /\
     xU < p_384 /\ yU < p_384 /\ xV < p_384 /\ yV < p_384 /\ W < p_384
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; st] s /\
               bignum_from_memory (st,6) s = xU /\
               bignum_from_memory (word_add st (word 48),6) s = yU /\
               bignum_from_memory (word_add st (word 96),6) s = xV /\
               bignum_from_memory (word_add st (word 144),6) s = yV /\
               bignum_from_memory (word_add st (word 192),6) s = W)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               p384_comb_last (&xU) (&yU) (&xV) (&yV) (&W) =
               (&(bignum_from_memory (out,6) s),
                &(bignum_from_memory (word_add out (word 48),6) s),
                &(bignum_from_memory (word_add out (word 96),6) s)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,144);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let p384_jscalarmulbase_begin_goal = c4_chain_subst c4_begin_depth c4_rel_begin
 `!st ep h2p x0 v0 x1 v1 x2 v2 x3 v3 pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (st,240);
          (ep,3552); (h2p,48)] /\
     ALL (nonoverlapping (st,240))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (ep,3552);
          (h2p,48)] /\
     x0 < p_384 /\ v0 < p_384 /\ x1 < p_384 /\ v1 < p_384 /\
     x2 < p_384 /\ v2 < p_384 /\ x3 < p_384 /\ v3 < p_384
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; ep; h2p] s /\
               bignum_from_memory (ep,6) s = x0 /\
               bignum_from_memory (word_add ep (word 48),6) s = v0 /\
               bignum_from_memory (word_add ep (word 1152),6) s = x1 /\
               bignum_from_memory (word_add ep (word 1200),6) s = v1 /\
               bignum_from_memory (word_add ep (word 2304),6) s = x2 /\
               bignum_from_memory (word_add ep (word 2352),6) s = v2 /\
               bignum_from_memory (word_add ep (word 3456),6) s = x3 /\
               bignum_from_memory (word_add ep (word 3504),6) s = v3 /\
               bignum_from_memory (h2p,6) s = p384_comb_h2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               ?W W3_ tA tB mA mA2 lB.
                 p384_comb_begin0 (&x0) (&v0) (&x1) (&v1) (&x2) (&v2)
                   (&x3) (&v3) = (W,W3_,tA,tB,mA,mA2,lB) /\
                 p384_comb_begin1 W W3_ tA tB mA mA2 lB (&x0) (&v0) (&x1)
                   (&v1) (&x2) (&v2) (&x3) (&v3) =
                 (&(bignum_from_memory (st,6) s),
                  &(bignum_from_memory (word_add st (word 48),6) s),
                  &(bignum_from_memory (word_add st (word 96),6) s),
                  &(bignum_from_memory (word_add st (word 144),6) s),
                  &(bignum_from_memory (word_add st (word 192),6) s)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,240);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

let p384_jscalarmulbase_column_goal =
  c4_chain_subst c4_column_depth c4_rel_column
 `!st ep h2p xU yU xV yV W x0 v0 x1 v1 x2 v2 x3 v3 pc stackpointer
   returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word d),d8))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (st,240);
          (ep,3552); (h2p,48)] /\
     ALL (nonoverlapping (st,240))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (ep,3552);
          (h2p,48)] /\
     xU < p_384 /\ yU < p_384 /\ xV < p_384 /\ yV < p_384 /\ W < p_384 /\
     x0 < p_384 /\ v0 < p_384 /\ x1 < p_384 /\ v1 < p_384 /\
     x2 < p_384 /\ v2 < p_384 /\ x3 < p_384 /\ v3 < p_384
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; ep; h2p] s /\
               bignum_from_memory (st,6) s = xU /\
               bignum_from_memory (word_add st (word 48),6) s = yU /\
               bignum_from_memory (word_add st (word 96),6) s = xV /\
               bignum_from_memory (word_add st (word 144),6) s = yV /\
               bignum_from_memory (word_add st (word 192),6) s = W /\
               bignum_from_memory (ep,6) s = x0 /\
               bignum_from_memory (word_add ep (word 48),6) s = v0 /\
               bignum_from_memory (word_add ep (word 1152),6) s = x1 /\
               bignum_from_memory (word_add ep (word 1200),6) s = v1 /\
               bignum_from_memory (word_add ep (word 2304),6) s = x2 /\
               bignum_from_memory (word_add ep (word 2352),6) s = v2 /\
               bignum_from_memory (word_add ep (word 3456),6) s = x3 /\
               bignum_from_memory (word_add ep (word 3504),6) s = v3 /\
               bignum_from_memory (h2p,6) s = p384_comb_h2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               ?W' W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
                 p384_comb_stage0 (&xU) (&yU) (&xV) (&yV) (&W)
                   (&x0) (&v0) (&x1) (&v1) (&x2) (&v2) (&x3) (&v3) =
                 (W',W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
                 p384_comb_stage1 W' W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
                 (&(bignum_from_memory (st,6) s),
                  &(bignum_from_memory (word_add st (word 48),6) s),
                  &(bignum_from_memory (word_add st (word 96),6) s),
                  &(bignum_from_memory (word_add st (word 144),6) s),
                  &(bignum_from_memory (word_add st (word 192),6) s)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,240);
                      memory :> bytes(word_sub stackpointer (word d),d)])`;;

(* The proof: the variables, the frame, the entry steps (npush pushes, the
   sub and nmov movs), the actions, the exit (add, pops, ret) and the
   final tactic. *)

let C4_CHAIN_ROUTINE_TAC vars depth npush nmov acts finaltac =
  let exec = P384_JSCALARMULBASE_ROUTINES_EXEC
  and mc = p384_jscalarmulbase_routines_mc in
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
  SUBGOAL_THEN `p384_comb_h2 < p_384` ASSUME_TAC THENL
   [REWRITE_TAC[p384_comb_h2; p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  X86_STEPS_TAC exec (1--(npush + 1 + nmov)) THEN
  C4_ACTIONS_TAC exec mc acts THEN
  W(fun (asl,w) -> let n = c4_state_num (asl,w) in
    X86_STEPS_TAC exec ((n+1)--(n+npush+2))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  finaltac;;

let c4_tuple_list tm =
  let rec dest tm = try let l,r = dest_pair tm in l::dest r with _ -> [tm] in
  dest tm;;

let C4_TWO_CHAINS_TAC def0 def1 args0 extra1 =
  W(fun (asl,w) ->
    let facts = c4_node_facts asl in
    let th0 = COMB_LET_MATCH def0 args0 facts in
    let outs0 = c4_tuple_list(rhs(concl th0)) in
    let th1 = COMB_LET_MATCH def1 (outs0 @ extra1) facts in
    MAP_EVERY EXISTS_TAC outs0 THEN CONJ_TAC THENL
     [ACCEPT_TAC th0; ACCEPT_TAC th1]);;

let c4_ints = map (fun v -> mk_comb(`(&):num->int`,mk_var(v,`:num`)));;

let c4_ent_args = c4_ints ["x0"; "v0"; "x1"; "v1"; "x2"; "v2"; "x3"; "v3"];;
let c4_st_args = c4_ints ["xU"; "yU"; "xV"; "yV"; "W"];;

let P384_JSCALARMULBASE_LAST = time prove
 (p384_jscalarmulbase_last_goal,
  C4_CHAIN_ROUTINE_TAC
   [`out:int64`; `st:int64`; `xU:num`; `yU:num`; `xV:num`; `yV:num`;
    `W:num`; `pc:num`]
   c4_last_depth 2 2 c4_actions_last
   (W(fun (asl,w) ->
      ACCEPT_TAC(COMB_LET_MATCH p384_comb_last c4_st_args
                  (c4_node_facts asl)))));;

let P384_JSCALARMULBASE_BEGIN = time prove
 (p384_jscalarmulbase_begin_goal,
  C4_CHAIN_ROUTINE_TAC
   [`st:int64`; `ep:int64`; `h2p:int64`; `x0:num`; `v0:num`; `x1:num`;
    `v1:num`; `x2:num`; `v2:num`; `x3:num`; `v3:num`; `pc:num`]
   c4_begin_depth 3 3 c4_actions_begin
   (C4_TWO_CHAINS_TAC p384_comb_begin0 p384_comb_begin1
      c4_ent_args c4_ent_args));;

let P384_JSCALARMULBASE_COLUMN = time prove
 (p384_jscalarmulbase_column_goal,
  C4_CHAIN_ROUTINE_TAC
   [`st:int64`; `ep:int64`; `h2p:int64`; `xU:num`; `yU:num`; `xV:num`;
    `yV:num`; `W:num`; `x0:num`; `v0:num`; `x1:num`; `v1:num`; `x2:num`;
    `v2:num`; `x3:num`; `v3:num`; `pc:num`]
   c4_column_depth 3 3 c4_actions_column
   (C4_TWO_CHAINS_TAC p384_comb_stage0 p384_comb_stage1
      (c4_st_args @ c4_ent_args) []));;

(* ------------------------------------------------------------------------- *)
(* The local routine transpose: the byte transposition of 16 rows of 32      *)
(* bytes (row r at rsi + 32 * r) into the 12 used lanes: for w < 12 the 16   *)
(* bytes w of the low halves of the rows at rdi + 96 * w and the 16 bytes w  *)
(* of the high halves at rdi + 96 * w + 48. The rows are taken as 16 int256  *)
(* values; c4_j16 f is the 128-bit word with byte r equal to f r.            *)
(* ------------------------------------------------------------------------- *)

let c4_j16 = new_definition
 `c4_j16 (f:num->byte) =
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

(* The statement, built as text: the 16 input rows (row r at src + 32 * r),
   the 24 output chunks and the 24 chunks in the MAYCHANGE. *)

let c4_trans_addr base off =
  if off = 0 then base else "word_add "^base^" (word "^string_of_int off^")";;

let c4_trans_rows =
  "["^String.concat "; " (map (fun r -> "row"^string_of_int r) (0--15))^"]";;

let c4_trans_inputs =
  String.concat " /\\\n              "
   (map (fun r -> "read (memory :> bytes256 ("^c4_trans_addr "src" (32 * r)^
                  ")) s = row"^string_of_int r) (0--15));;

let c4_trans_outputs =
  String.concat " /\\\n              "
   (flat(map (fun w -> map (fun h ->
     "read (memory :> bytes128 ("^c4_trans_addr "dst" (96 * w + 48 * h)^
     ")) s = c4_j16 (\\r. word_subword (EL r "^c4_trans_rows^":int256) ("^
     string_of_int(128 * h + 8 * w)^",8))") [0;1]) (0--11)));;

let c4_trans_chunks =
  String.concat "; "
   (flat(map (fun w -> map (fun h ->
     "memory :> bytes128 ("^c4_trans_addr "dst" (96 * w + 48 * h)^")")
     [0;1]) (0--11)));;

let p384_jscalarmulbase_transpose_goal = parse_term(
  "!src dst shp "^String.concat " " (map (fun r -> "row"^string_of_int r) (0--15))^
  " pc stackpointer returnaddress.\n\
   ALL (nonoverlapping (word_sub stackpointer (word 392),400))\n\
       [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (src,512);\n\
        (dst,1120); (shp,32)] /\\\n\
   ALL (nonoverlapping (dst,1120))\n\
       [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (src,512);\n\
        (shp,32)]\n\
   ==> ensures x86\n\
        (\\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\\\n\
             read RIP s = word(pc + "^string_of_int c4_rel_transpose^") /\\\n\
             read RSP s = stackpointer /\\\n\
             read (memory :> bytes64 stackpointer) s = returnaddress /\\\n\
             read RSI s = src /\\ read RDI s = dst /\\ read RDX s = shp /\\\n\
             read (memory :> bytes256 shp) s =\n\
             word 0x0f0b07030e0a06020d0905010c0804000f0b07030e0a06020d0905010c080400 /\\\n              "^
  c4_trans_inputs^")\n\
        (\\s. read RIP s = returnaddress /\\\n\
             read RSP s = word_add stackpointer (word 8) /\\\n              "^
  c4_trans_outputs^")\n\
        (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,\n\
         MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM15] ,,\n\
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,\n\
         MAYCHANGE ["^c4_trans_chunks^"] ,,\n\
         MAYCHANGE [memory :> bytes(word_sub stackpointer (word 392),392)])");;

(* Symbolic simulation with the SIMD terms normalized after each step (as
   SIMD_SIMPLIFY_TAC of common/mlkem_mldsa.ml does). *)

let C4_SIMD_SIMPLIFY_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV WORD_SUBWORD_AND ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let C4_SIMD_SIMPLIFY_TAC =
  let x86_simdable =
    can (term_match [] `read X (s:x86state):int256 = whatever`) in
  TRY(FIRST_X_ASSUM
   (ASSUME_TAC o CONV_RULE(RAND_CONV C4_SIMD_SIMPLIFY_CONV) o
    check (x86_simdable o concl)));;

let C4_SIMD_STEPS_TAC exec ns =
  MAP_EVERY (fun n -> X86_STEPS_TAC exec [n] THEN C4_SIMD_SIMPLIFY_TAC) ns;;

let P384_JSCALARMULBASE_TRANSPOSE = time prove
 (p384_jscalarmulbase_transpose_goal,
  MAP_EVERY X_GEN_TAC
   ([`src:int64`; `dst:int64`; `shp:int64`] @
    map (fun r -> mk_var("row"^string_of_int r,`:int256`)) (0--15) @
    [`pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC 392 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P384_JSCALARMULBASE_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  C4_SIMD_STEPS_TAC P384_JSCALARMULBASE_ROUTINES_EXEC (1--178) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[c4_j16] THEN
  CONV_TAC(TOP_DEPTH_CONV(BETA_CONV ORELSEC EL_CONV)) THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas for the byte-plane lookups (the local routine      *)
(* lookup). A plane is 128 bytes (byte b of the 128 entries of a table);     *)
(* the routine takes 16 index bytes i_j (j < 16; only j < 12 are used) and   *)
(* for each plane b selects byte 128 * b + i_j of the x planes and of the y  *)
(* planes (the latter complemented under the mask byte j), giving the plane  *)
(* result c4_plane X Y ctl negm b (x bytes in the low lane, y bytes in the   *)
(* high lane). The control of group g (16 entries) for index byte i is       *)
(* c4_cb i g = (i XOR 16 * g) + 0x70: vpshufb with it gives byte i - 16 g of *)
(* the group if i lies in it, and 0 otherwise.                               *)
(* ------------------------------------------------------------------------- *)

let c4_cb = new_definition
 `c4_cb (i:byte) g = word_add (word_xor i (word (16 * g))) (word 112):byte`;;

let c4_ctrl = new_definition
 `c4_ctrl (ctl:int128) g =
    (word_join (c4_j16 (\j. c4_cb (word_subword ctl (8 * j,8)) (2 * g + 1)))
               (c4_j16 (\j. c4_cb (word_subword ctl (8 * j,8)) (2 * g)))
     :int256)`;;

let c4_ctlb = new_definition
 `c4_ctlb (ctl:int128) j = val(word_subword ctl (8 * j,8):byte)`;;

let c4_pbyte = new_definition
 `c4_pbyte (Z:num) b i = word((Z DIV 2 EXP (8 * (128 * b + i))) MOD 256):byte`;;

let c4_plane = new_definition
 `c4_plane X Y (ctl:int128) (negm:int128) b =
    (word_join
      (c4_j16 (\j. word_xor (c4_pbyte Y b (c4_ctlb ctl j))
                            (word_subword negm (8 * j,8))))
      (c4_j16 (\j. c4_pbyte X b (c4_ctlb ctl j))):int256)`;;

(* The selection of one byte from the 8 groups of a plane: the form the code
   computes for byte j of a lane, with the group words t0..t7 taken from the
   four 32-byte loads g0..g3 (low lanes: even groups). *)

let c4_psel = new_definition
 `c4_psel (t:int128) (c:byte) =
    if bit 7 c then word 0
    else word_subword t (8 * val(word_subword c (0,4):4 word),8):byte`;;

let C4_SUBWORD_DIVMOD = prove
 (`!Z a p. p + 8 <= 256
           ==> word_subword (word((Z DIV 2 EXP a) MOD 2 EXP 256):int256)
                            (p,8):byte =
               word((Z DIV 2 EXP (a + p)) MOD 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_subword] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_256; MOD_MOD_REFL] THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (a + 256) (a + p + 8) = a + p + 8` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; GSYM EXP_ADD; ADD_ASSOC]);;

let C4_SEL =
  let g k =
    if k = 0 then `word((Z DIV 2 EXP (8 * m)) MOD 2 EXP 256):int256`
    else subst [mk_small_numeral(32 * k),`c:num`]
          `word((Z DIV 2 EXP (8 * (m + c))) MOD 2 EXP 256):int256` in
  let lhs_tm = subst [g 0,`g0:int256`; g 1,`g1:int256`;
                      g 2,`g2:int256`; g 3,`g3:int256`]
   `word_xor
     (word_xor
       (word_xor
         (word_xor (c4_psel (word_subword (g0:int256) (0,128)) (c4_cb i 0))
                   (c4_psel (word_subword (g1:int256) (0,128)) (c4_cb i 2)))
         (c4_psel (word_subword (g2:int256) (0,128)) (c4_cb i 4)))
       (c4_psel (word_subword (g3:int256) (0,128)) (c4_cb i 6)))
     (word_xor
       (word_xor
         (word_xor (c4_psel (word_subword (g0:int256) (128,128)) (c4_cb i 1))
                   (c4_psel (word_subword (g1:int256) (128,128)) (c4_cb i 3)))
         (c4_psel (word_subword (g2:int256) (128,128)) (c4_cb i 5)))
       (c4_psel (word_subword (g3:int256) (128,128)) (c4_cb i 7))):byte`
  and rhs_tm = `word((Z DIV 2 EXP (8 * (m + k))) MOD 256):byte` in
  let kth = time prove
   (list_mk_forall([`k:num`],
     mk_imp(`k < 128`,
       list_mk_forall([`Z:num`; `m:num`],
         mk_eq(subst [`word k:byte`,`i:byte`] lhs_tm, rhs_tm)))),
    CONV_TAC EXPAND_CASES_CONV THEN
    REWRITE_TAC[c4_psel; c4_cb] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
    REWRITE_TAC[WORD_XOR_0] THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
    REWRITE_TAC[WORD_XOR_0] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 256`)] THEN
    SIMP_TAC[C4_SUBWORD_DIVMOD; ARITH] THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; GSYM ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  prove
   (list_mk_forall([`i:byte`; `Z:num`; `m:num`],
     mk_imp(`val(i:byte) < 128`,
       mk_eq(lhs_tm, subst [`val(i:byte)`,`k:num`] rhs_tm))),
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP kth) THEN
    REWRITE_TAC[WORD_VAL]);;

(* ------------------------------------------------------------------------- *)
(* The local routine lookup: the 12 lookups of one table.                    *)
(* ------------------------------------------------------------------------- *)

let c4_kconsts = new_definition
 `c4_kconsts = 0xf0b07030e0a06020d0905010c0804000f0b07030e0a06020d0905010c08040070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707060606060606060606060606060606060505050505050505050505050505050504040404040404040404040404040404030303030303030303030303030303030202020202020202020202020202020201010101010101010101010101010101000000000000000000000000000000000`;;

let c4_negv = new_definition
 `c4_negv (negm:int128) = (word_join negm (word 0:int128):int256)`;;

let c4_selx = new_definition
 `c4_selx X (ctl:int128) w =
    nsum (0..47) (\b. val(c4_pbyte X b (c4_ctlb ctl w)) * 2 EXP (8 * b))`;;

let c4_selv = new_definition
 `c4_selv Y (ctl:int128) (negm:int128) w =
    nsum (0..47) (\b. val(word_xor (c4_pbyte Y b (c4_ctlb ctl w))
                                    (word_subword negm (8 * w,8))) *
                      2 EXP (8 * b))`;;

(* A 32-byte read inside a larger byte region. *)

let C4_READ_BYTES256_SUB = prove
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

let p384_jscalarmulbase_lookup_goal =
  subst [mk_small_numeral c4_rel_lookup,`off:num`]
 `!out xp ctlp negp kp X Y ctl negm pc stackpointer returnaddress.
     (!j. j < 16 ==> c4_ctlb ctl j < 128) /\
     ALL (nonoverlapping (word_sub stackpointer (word 1944),1952))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (out,1152);
          (xp,30720); (ctlp,16); (negp,16); (kp,192)] /\
     ALL (nonoverlapping (out,1152))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (xp,30720);
          (ctlp,16); (negp,16); (kp,192)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; xp; ctlp; negp; kp] s /\
               read (memory :> bytes(xp,6144)) s = X /\
               read (memory :> bytes(word_add xp (word 24576),6144)) s = Y /\
               read (memory :> bytes128 ctlp) s = ctl /\
               read (memory :> bytes128 negp) s = negm /\
               read (memory :> bytes(kp,192)) s = c4_kconsts)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               !w. w < 12
                   ==> read (memory :> bytes(word_add out (word(96 * w)),48)) s =
                       c4_selx X ctl w /\
                       read (memory :> bytes(word_add out (word(96 * w + 48)),48)) s =
                       c4_selv Y ctl negm w)
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RCX; RDX; RSI; RDI] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,1152);
                      memory :> bytes(word_sub stackpointer (word 1944),1944)])`;;

(* Byte-wise equality of 256-bit words, and the byte extraction conversion
   (word_subword pushed through xor, and, or, joins and subwords). *)

let C4_WORD256_BYTES = prove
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

let C4_WORD256_BYTES_LIST =
  CONV_RULE(RAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV))
   (SPEC_ALL C4_WORD256_BYTES);;

let C4_BYTE_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV WORD_SUBWORD_XOR ORELSEC REWR_CONV WORD_SUBWORD_AND ORELSEC
    REWR_CONV WORD_SUBWORD_OR ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let C4_BYTES256_TAC defs =
  GEN_REWRITE_TAC I [C4_WORD256_BYTES_LIST] THEN
  REWRITE_TAC defs THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN CONV_TAC(BINOP_CONV C4_BYTE_CONV) THEN
  REWRITE_TAC[];;

(* Reading 16 bytes three times, and the value of a c4_j16. *)

let C4_BYTES48 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,48)) s =
     val(read (memory :> bytes128 a) s) +
     2 EXP 128 * val(read (memory :> bytes128 (word_add a (word 16))) s) +
     2 EXP 256 * val(read (memory :> bytes128 (word_add a (word 32))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128] THEN
  REWRITE_TAC[ARITH_RULE `128 = 8 * 16`; READ_BYTES_MOD_LEN] THEN
  REWRITE_TAC[ARITH_RULE `48 = 16 + 32 /\ 32 = 16 + 16`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let C4_VAL_J16 = prove
 (`!f. val(c4_j16 f) = nsum (0..15) (\r. val(f r:byte) * 2 EXP (8 * r))`,
  GEN_TAC THEN REWRITE_TAC[c4_j16] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
           DIMINDEX_64; DIMINDEX_128; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* Tactics for the parts of the proof: the reads of the constants, the
   loads of a plane, the bounds of the index bytes, a plane result byte by
   byte, and the counter. *)

let C4_KCONST_TAC sv =
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         subst [sv,`s:x86state`] `read (memory :> bytes(kp,192)) s`
      then
        MP_TAC(CONV_RULE(RAND_CONV(RAND_CONV(LAND_CONV(LAND_CONV
                (REWRITE_CONV[c4_kconsts])) THENC NUM_REDUCE_CONV)))
         (MATCH_MP C4_READ_BYTES256_SUB
           (CONJ th (ARITH_RULE(subst [mk_small_numeral k,`k:num`]
                                       `k + 32 <= 192`)))))
      else NO_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC) [0;32;64;96;128;160];;

let c4_lookup_inv = `\i s.
 (read RSP s = word_add stackpointer (word 400) /\
  read (memory :> bytes64 (word_add stackpointer (word 1944))) s =
  returnaddress /\
  read RSI s = word_add xp (word(128 * i)) /\
  read RDX s = word_add stackpointer (word(400 + 32 * i)) /\
  read RCX s = word(48 - i) /\
  read RDI s = out /\ read R8 s = kp /\
  read YMM7 s = c4_negv negm /\
  read YMM8 s = c4_ctrl ctl 0 /\ read YMM9 s = c4_ctrl ctl 1 /\
  read YMM10 s = c4_ctrl ctl 2 /\ read YMM11 s = c4_ctrl ctl 3 /\
  read (memory :> bytes(xp,6144)) s = X /\
  read (memory :> bytes(word_add xp (word 24576),6144)) s = Y /\
  read (memory :> bytes(kp,192)) s = c4_kconsts /\
  (!b. b < i
       ==> read (memory :> bytes256
                  (word_add stackpointer (word(400 + 32 * b)))) s =
           c4_plane X Y ctl negm b)) /\
 (read ZF s <=> i = 48)`;;

(* The 8 loads of a plane-loop iteration, from the x and y plane groups. *)

let C4_LOADS_TAC =
  let ks = map (fun c -> if c = 0 then `128 * i`
                         else mk_binop `(+):num->num->num` `128 * i`
                                (mk_small_numeral c)) [0;32;64;96] in
  let bound k = MP (ARITH_RULE(mk_imp(`i < 48`,
                      subst [k,`k:num`] `k + 32 <= 6144`)))
                   (ASSUME `i < 48`) in
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = `read (memory :> bytes(xp,6144)) s0`
      then MP_TAC(MATCH_MP C4_READ_BYTES256_SUB (CONJ th (bound k)))
      else NO_TAC) THEN DISCH_TAC) ks THEN
  MAP_EVERY (fun (k,c) ->
    let addr = mk_comb(mk_comb(`word_add:int64->int64->int64`,`xp:int64`),
                 mk_comb(`word:num->int64`,
                   mk_binop `(+):num->num->num` `128 * i`
                     (mk_small_numeral c))) in
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         `read (memory :> bytes(word_add xp (word 24576),6144)) s0`
      then
        let th1 = MATCH_MP C4_READ_BYTES256_SUB (CONJ th (bound k)) in
        let eq = WORD_RULE
         (mk_eq(rand(rand(rand(rator(lhand(concl th1))))),addr)) in
        MP_TAC(REWRITE_RULE[eq] th1)
      else NO_TAC) THEN DISCH_TAC)
   (zip ks [24576;24608;24640;24672]);;

let C4_CTL_BOUNDS_TAC =
  FIRST_ASSUM(fun th ->
    if can (term_match [] `!j. j < 16 ==> c4_ctlb ctl j < 128`) (concl th)
    then
      MAP_EVERY (fun j ->
        ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV
         (REWRITE_RULE[c4_ctlb]
           (MP (SPEC (mk_small_numeral j) th)
               (ARITH_RULE(subst [mk_small_numeral j,`j:num`] `j < 16`))))))
       (0--15)
    else NO_TAC);;

let C4_PLANE_BYTE_TAC =
  CONV_TAC(LAND_CONV C4_BYTE_CONV) THEN
  REWRITE_TAC[c4_ctrl; c4_negv; c4_plane; c4_j16; c4_pbyte; c4_ctlb] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(BINOP_CONV C4_BYTE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 256`)] THEN
  REWRITE_TAC[GSYM c4_psel; WORD_XOR_0] THEN ASM_SIMP_TAC[C4_SEL];;

let C4_PLANE_TAC =
  C4_CTL_BOUNDS_TAC THEN
  GEN_REWRITE_TAC I [C4_WORD256_BYTES_LIST] THEN
  REPEAT CONJ_TAC THEN C4_PLANE_BYTE_TAC;;

let C4_COUNTER_TAC =
  UNDISCH_TAC `i < 48` THEN SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let c4_trans_ilist =
  [`read RSI s`; `read RDI s`; `read RDX s`] @
  map (fun r -> if r = 0 then `read (memory :> bytes256 (read RSI s)) s`
                else subst [mk_small_numeral(32*r),`k:num`]
                 `read (memory :> bytes256 (word_add (read RSI s) (word k))) s`)
      (0--15) @
  [`pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let C4_TRANSPOSE_CALL_TAC n =
  X86_SUBROUTINE_SIM_TAC
   (p384_jscalarmulbase_routines_mc,P384_JSCALARMULBASE_ROUTINES_EXEC,0,
    p384_jscalarmulbase_routines_mc,P384_JSCALARMULBASE_TRANSPOSE)
   c4_trans_ilist n;;

let P384_JSCALARMULBASE_LOOKUP = time prove
 (p384_jscalarmulbase_lookup_goal,
  let exec = P384_JSCALARMULBASE_ROUTINES_EXEC in
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `xp:int64`; `ctlp:int64`; `negp:int64`; `kp:int64`;
    `X:num`; `Y:num`; `ctl:int128`; `negm:int128`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 1944 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_WHILE_PUP_TAC `48`
   (mk_binop `(+):num->num->num` `pc:num`
      (mk_small_numeral(c4_rel_lookup + 0x62)))
   (mk_binop `(+):num->num->num` `pc:num`
      (mk_small_numeral(c4_rel_lookup + 0xfb)))
   c4_lookup_inv THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[ARITH_RULE `~(48 = 0)`] THEN REPEAT CONJ_TAC THENL
   [(*** The prologue: the controls ***)
    ENSURES_INIT_TAC "s0" THEN C4_KCONST_TAC `s0:x86state` THEN
    C4_SIMD_STEPS_TAC exec (1--16) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; SUB_0; LT] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REPEAT CONJ_TAC THEN C4_BYTES256_TAC [c4_negv; c4_ctrl; c4_j16; c4_cb];

    (*** One plane ***)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    C4_LOADS_TAC THEN
    C4_SIMD_STEPS_TAC exec (1--30) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE;
      CONV_TAC WORD_RULE;
      C4_COUNTER_TAC;
      X_GEN_TAC `b:num` THEN DISCH_TAC THEN ASM_CASES_TAC `b:num < i` THENL
       [FIRST_X_ASSUM(fun th ->
          if is_forall(concl th) && can (find_term ((=) `c4_plane`)) (concl th)
          then MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `b:num = i` SUBST_ALL_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN C4_PLANE_TAC];
      C4_COUNTER_TAC];

    (*** The loop back ***)
    REPEAT STRIP_TAC THEN X86_SIM_TAC exec (1--1);

    (*** The transposition of the three blocks of 16 planes ***)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) && can (find_term ((=) `c4_plane`)) (concl th)
      then MAP_EVERY (fun b ->
        ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV
         (MP (SPEC (mk_small_numeral b) th)
             (ARITH_RULE(subst [mk_small_numeral b,`b:num`] `b < 48`)))))
        (0--47)
      else NO_TAC) THEN
    C4_KCONST_TAC `s0:x86state` THEN
    X86_STEPS_TAC exec (1--4) THEN C4_TRANSPOSE_CALL_TAC 5 THEN
    X86_STEPS_TAC exec (6--8) THEN C4_TRANSPOSE_CALL_TAC 9 THEN
    X86_STEPS_TAC exec (10--12) THEN C4_TRANSPOSE_CALL_TAC 13 THEN
    X86_STEPS_TAC exec (14--16) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[C4_BYTES48] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[C4_VAL_J16; c4_selx; c4_selv] THEN
    CONV_TAC(DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC(DEPTH_CONV(BETA_CONV ORELSEC EL_CONV)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[c4_plane; c4_j16] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    CONV_TAC C4_BYTE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN CONV_TAC NUM_RING]);;

(* ------------------------------------------------------------------------- *)
(* The local routine digits: the 48 entry indices and negation masks from    *)
(* B = p384_comb_b n. Output: for table t < 4 the 16 index bytes at          *)
(* out + 16 * t (byte j = p384_comb_idx n j t for j < 12, 0 above) and the   *)
(* 16 mask bytes at out + 64 + 16 * t (0xff iff p384_comb_neg n j t, j < 12, *)
(* 0 above). The loop over the columns j = 0..11 keeps B DIV 2^j in         *)
(* r8, r9, r10, r11, rbx, rbp and the 8 vectors in ymm0-ymm7: each step      *)
(* shifts a vector right by one byte and puts the new byte at byte 15        *)
(* (c4_vacc); a final shift by 4 bytes puts column j at byte j.              *)
(* ------------------------------------------------------------------------- *)

let c4_dwin = new_definition
 `c4_dwin B j s =
    nsum (0..7) (\u. 2 EXP u * (B DIV 2 EXP (96 * s + 12 * u + j)) MOD 2)`;;

let c4_idxf = new_definition
 `c4_idxf w = if ODD(w DIV 128) then w MOD 128 else 127 - w MOD 128`;;

let c4_mskf = new_definition
 `c4_mskf w = if ODD(w DIV 128) then 255 else 0`;;

let c4_digidx = new_definition
 `c4_digidx B j s = c4_idxf (c4_dwin B j s)`;;

let c4_digmsk = new_definition
 `c4_digmsk B j s = c4_mskf (c4_dwin B j s)`;;

let c4_vacc = define
 `c4_vacc (f:num->num) 0 = (word 0:int128) /\
  c4_vacc f (SUC i) =
    word_or (word_ushr (c4_vacc f i) 8)
            (word_shl (word_zx (word (f i):byte)) 120)`;;

let C4_MOD2_LT = ARITH_RULE `!x. x MOD 2 < 2`;;

let C4_MOD2_BOUNDS_TAC =
  W(fun (asl,w) ->
    MAP_EVERY (fun t -> MP_TAC(SPEC (lhand t) C4_MOD2_LT))
     (find_terms (fun t -> is_binop `(MOD):num->num->num` t &&
                           rand t = `2`) w));;

let C4_DWIN_BOUND = prove
 (`!B j s. c4_dwin B j s < 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c4_dwin] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN C4_MOD2_BOUNDS_TAC THEN ARITH_TAC);;

let C4_DWIN_TOP = prove
 (`!B j s. ODD(c4_dwin B j s DIV 128) <=> ODD(B DIV 2 EXP (96 * s + 84 + j))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `c4_dwin B j s DIV 128 = (B DIV 2 EXP (96 * s + 84 + j)) MOD 2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC
     `nsum (0..6) (\u. 2 EXP u * (B DIV 2 EXP (96 * s + 12 * u + j)) MOD 2)` THEN
    REWRITE_TAC[c4_dwin] THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN C4_MOD2_BOUNDS_TAC THEN ARITH_TAC;
    SIMP_TAC[ODD_MOD_EVEN; ARITH]]);;

let C4_DIGIDX_COMB = prove
 (`!n j s. p384_comb_idx n j s = c4_digidx (p384_comb_b n) j s`,
  REWRITE_TAC[p384_comb_idx; p384_comb_top; c4_digidx; c4_idxf;
              GSYM C4_DWIN_TOP; p384_comb_win; GSYM c4_dwin]);;

let C4_COMB_B_BOUND = prove
 (`!n. p384_comb_b n < 2 EXP 384`,
  GEN_TAC THEN SUBGOAL_THEN `p384_comb_kodd n < 2 EXP 384` MP_TAC THENL
   [REWRITE_TAC[p384_comb_kodd] THEN
    MP_TAC(SPECL [`n:num`; `n_384`] MOD_LT_EQ) THEN
    REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
    COND_CASES_TAC THEN ARITH_TAC;
    REWRITE_TAC[p384_comb_b] THEN ARITH_TAC]);;

let C4_READ_BYTES64_SUB = prove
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

(* The shifts of B by one bit at the end of each column. *)

let C4_SHRD_LEMMA = prove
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

let C4_USHR_LEMMA = prove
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

let C4_WORD64_MOD =
  REWRITE_RULE[DIMINDEX_64] (INST_TYPE [`:64`,`:N`] WORD_MOD_SIZE);;

(* The six words of B from the 48 bytes at kb (state sv). *)

let C4_BLOAD_TAC sv =
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         subst [sv,`s:x86state`] `read (memory :> bytes(kb,48)) s`
      then
        MP_TAC(MATCH_MP C4_READ_BYTES64_SUB
           (CONJ th (ARITH_RULE(subst [mk_small_numeral k,`k:num`]
                                       `k + 8 <= 48`))))
      else NO_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; DIV_1; EXP] THEN DISCH_TAC) [0;8;16;24;32;40];;

let p384_jscalarmulbase_digits_goal =
  rhs(concl(GEN_REWRITE_CONV DEPTH_CONV [ADD_0]
   (subst [mk_small_numeral c4_rel_digits,`off:num`]
 `!out kb n pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 16),24))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (out,128);
          (kb,48)] /\
     ALL (nonoverlapping (out,128))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (kb,48)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; kb] s /\
               bignum_from_memory (kb,6) s = p384_comb_b n)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               !t. t < 4
                   ==> read (memory :> bytes128 (word_add out (word(16 * t)))) s =
                       c4_j16 (\j. if j < 12 then word(p384_comb_idx n j t)
                                   else word 0) /\
                       read (memory :> bytes128
                              (word_add out (word(64 + 16 * t)))) s =
                       c4_j16 (\j. if j < 12 /\ p384_comb_neg n j t
                                   then word 255 else word 0))
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP; RAX; RCX; RSI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,128);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`)));;

(* The loop invariant at the loop head (pc + 0x40) for column i; the flag
   part only at the jne (pc + 0x238). *)

let c4_digits_inv = `\i s.
 (read RSP s = stackpointer /\
  read (memory :> bytes64 (word_add stackpointer (word 16))) s =
  returnaddress /\
  read (memory :> bytes64 (word_add stackpointer (word 8))) s = init_RBX /\
  read (memory :> bytes64 stackpointer) s = init_RBP /\
  read RDI s = out /\ read RSI s = word i /\
  read R8 s = word(B DIV 2 EXP i) /\
  read R9 s = word(B DIV 2 EXP (64 + i)) /\
  read R10 s = word(B DIV 2 EXP (128 + i)) /\
  read R11 s = word(B DIV 2 EXP (192 + i)) /\
  read RBX s = word(B DIV 2 EXP (256 + i)) /\
  read RBP s = word(B DIV 2 EXP (320 + i)) /\
  read YMM9 s = word 0 /\
  read YMM0 s = word_zx(c4_vacc (\j. c4_digidx B j 0) i) /\
  read YMM1 s = word_zx(c4_vacc (\j. c4_digidx B j 1) i) /\
  read YMM2 s = word_zx(c4_vacc (\j. c4_digidx B j 2) i) /\
  read YMM3 s = word_zx(c4_vacc (\j. c4_digidx B j 3) i) /\
  read YMM4 s = word_zx(c4_vacc (\j. c4_digmsk B j 0) i) /\
  read YMM5 s = word_zx(c4_vacc (\j. c4_digmsk B j 1) i) /\
  read YMM6 s = word_zx(c4_vacc (\j. c4_digmsk B j 2) i) /\
  read YMM7 s = word_zx(c4_vacc (\j. c4_digmsk B j 3) i)) /\
 (read ZF s <=> i = 12)`;;

(* Canonical forms of the registers during the simulation of the loop body:
   after the 8 bit tests and add-with-carries of table t, RCX holds
   word(c4_dwin B i t) (C4_WIN_CONV); then RAX the shifted index byte and
   RCX the shifted mask byte (C4_W256_CONV, 256 cases on c4_dwin), and the
   vectors their c4_vacc step (C4_VEC_CONV, WORD_BLAST). The abstract
   lemmas are proved once and cached. *)

let C4_CANON_TAC c sn conv =
  FIRST_X_ASSUM(fun th ->
    let t = concl th in
    if is_eq t && is_comb(lhs t) && rand(lhs t) = sn &&
       is_comb(rator(lhs t)) && rand(rator(lhs t)) = c
    then ASSUME_TAC(TRANS th (conv (rhs t)))
    else NO_TAC);;

let C4_BITVAL_DIV bt c =
  let e = if c = 0 then `i:num`
          else mk_binop `(+):num->num->num` (mk_small_numeral c) `i:num` in
  let kth = ARITH_RULE(mk_binop `(<):num->num->bool` (rand(rator bt)) `64`) in
  prove(mk_eq(mk_comb(`bitval`,bt),
              subst [e,`e:num`] `(B DIV 2 EXP e) MOD 2`),
    REWRITE_TAC[BITVAL_BIT_WORD; DIMINDEX_64; kth] THEN
    REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC);;

let C4_DWIN_EXPAND_CONV =
  REWR_CONV c4_dwin THENC EXPAND_NSUM_CONV THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[ADD_ASSOC] THENC NUM_REDUCE_CONV THENC
  REWRITE_CONV[ADD_CLAUSES];;

let c4_win_cache = ref ([]:(term*thm)list);;

let C4_WIN_CONV t tm =
  let is_bitw x = match x with
      Comb(Comb(Const("bit",_),_),_) -> true | _ -> false in
  let bts = setify (find_terms is_bitw tm) in
  let info = map (fun bt ->
      let k = dest_small_numeral(rand(rator bt)) in
      let e = rand(rand(rand(rand bt))) in
      let m = if is_var e then 0 else dest_small_numeral(lhand e) in
      let c = m + k in
      ((c - 96 * t) / 12, bt, c)) bts in
  let bvars = map (fun u -> mk_var("b"^string_of_int u,`:bool`)) (0--7) in
  let tm' = subst (map (fun (u,bt,_) -> el u bvars,bt) info) tm in
  let sumtm = list_mk_binop `(+):num->num->num`
    (map (fun u -> let bv = mk_comb(`bitval`,el u bvars) in
                   if u = 0 then bv
                   else mk_binop `( * ):num->num->num`
                         (mk_small_numeral(1 lsl u)) bv) (0--7)) in
  let absth =
    try assoc tm' !c4_win_cache with Failure _ ->
    let th = prove(list_mk_forall(bvars,mk_eq(tm',mk_comb(`word:num->int64`,sumtm))),
      REPEAT GEN_TAC THEN
      SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
      REWRITE_TAC[GSYM WORD_ADD; WORD_ZX_WORD; DIMINDEX_32] THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ x = y ==> x MOD n = y`) THEN
      MAP_EVERY (fun b -> MP_TAC(SPEC b BITVAL_BOUND)) bvars THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC) in
    (c4_win_cache := (tm',th)::(!c4_win_cache); th) in
  let th1 = SPECL (map (fun u -> let (_,bt,_) = find (fun (u',_,_) -> u' = u) info
                                 in bt) (0--7)) absth in
  let bitths = map (fun (_,bt,c) -> C4_BITVAL_DIV bt c) info in
  let dw = list_mk_comb(`c4_dwin`,[`B:num`; `i:num`; mk_small_numeral t]) in
  let th2 = prove(mk_eq(rand(rhs(concl th1)),dw),
    REWRITE_TAC bitths THEN CONV_TAC(RAND_CONV C4_DWIN_EXPAND_CONV) THEN
    ARITH_TAC) in
  TRANS th1 (AP_TERM `word:num->int64` th2);;

let c4_w256_cache = ref ([]:(term*thm)list);;

let C4_W256_CONV fdef ftm foldth tm =
  let wt = find_term (fun x -> try fst(dest_const(fst(strip_comb x))) = "c4_dwin"
                               with Failure _ -> false) tm in
  let wv = `w:num` in
  let tm' = subst [wv,wt] tm in
  let rhs_of w =
    mk_comb(mk_comb(`word_shl:int64->num->int64`,
      mk_comb(`word_zx:byte->int64`,mk_comb(`word:num->byte`,mk_comb(ftm,w)))),
      `56`) in
  let absth =
    try assoc tm' !c4_w256_cache with Failure _ ->
    let th = prove(mk_forall(wv,mk_imp(`w < 256`,mk_eq(tm',rhs_of wv))),
      CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[fdef] THEN
      CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
      REWRITE_TAC[] THEN
      CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
      REWRITE_TAC[]) in
    (c4_w256_cache := (tm',th)::(!c4_w256_cache); th) in
  let args = snd(strip_comb wt) in
  let th1 = MP (SPEC wt absth) (SPECL args C4_DWIN_BOUND) in
  CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV(REWR_CONV(GSYM foldth)))) th1;;

let C4_IDXV_CONV = C4_W256_CONV c4_idxf `c4_idxf` (SPEC_ALL c4_digidx);;
let C4_MSKV_CONV = C4_W256_CONV c4_mskf `c4_mskf` (SPEC_ALL c4_digmsk);;

let c4_vec_cache = ref ([]:(term*thm)list);;

let C4_VEC_CONV tm =
  let xt = find_term (fun x -> try fst(dest_const(fst(strip_comb x))) = "c4_vacc"
                               with Failure _ -> false) tm in
  let yt = find_term (fun x -> match x with
       Comb(Const("word",_),a) ->
         (try let c = fst(dest_const(fst(strip_comb a))) in
              c = "c4_digidx" || c = "c4_digmsk"
          with Failure _ -> false)
     | _ -> false) tm in
  let xv = `x:int128` and yv = `y:byte` in
  let tm' = subst [xv,xt; yv,yt] tm in
  let tgt = `(word_zx:int128->int256)
               (word_or (word_ushr x 8) (word_shl (word_zx (y:byte)) 120))` in
  let absth =
    try assoc tm' !c4_vec_cache with Failure _ ->
    let th = prove(list_mk_forall([xv;yv],mk_eq(tm',tgt)),
                   REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST) in
    (c4_vec_cache := (tm',th)::(!c4_vec_cache); th) in
  SPECL [xt;yt] absth;;

(* The simulation of the block of table t (32 instructions) from state
   32 * t. *)

let C4_DTABLE_TAC exec t =
  let n0 = 32 * t in
  let st k = mk_var("s"^string_of_int(n0 + k),`:x86state`) in
  let ymm k = mk_const("YMM"^string_of_int k,[]) in
  X86_STEPS_TAC exec ((n0+1)--(n0+17)) THEN
  C4_CANON_TAC `RCX` (st 17) (C4_WIN_CONV t) THEN
  X86_STEPS_TAC exec ((n0+18)--(n0+23)) THEN
  C4_CANON_TAC `RAX` (st 23) C4_IDXV_CONV THEN
  X86_STEPS_TAC exec ((n0+24)--(n0+26)) THEN
  C4_CANON_TAC (ymm t) (st 26) C4_VEC_CONV THEN
  X86_STEPS_TAC exec ((n0+27)--(n0+29)) THEN
  C4_CANON_TAC `RCX` (st 29) C4_MSKV_CONV THEN
  X86_STEPS_TAC exec ((n0+30)--(n0+32)) THEN
  C4_CANON_TAC (ymm(t + 4)) (st 32) C4_VEC_CONV;;

(* The end of the loop body: the counter, the flag and the shifted B. *)

let C4_DCOUNTER_TAC =
  UNDISCH_TAC `i < 12` THEN SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let C4_DBODY_FINISH_TAC =
  FIRST
   [REWRITE_TAC[WORD_ADD] THEN NO_TAC;
    MATCH_MP_TAC C4_SHRD_LEMMA THEN ARITH_TAC;
    MATCH_MP_TAC C4_USHR_LEMMA THEN CONJ_TAC THENL
     [TRANS_TAC LTE_TRANS `2 EXP 384` THEN ASM_REWRITE_TAC[LE_EXP] THEN
      ARITH_TAC;
      ARITH_TAC];
    REWRITE_TAC[GSYM ADD1; c4_vacc] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[] THEN NO_TAC;
    C4_DCOUNTER_TAC];;

(* After the loop: the final 4-byte shifts and stores, and the complement of
   byte 11 of the masks (column 11 is looked up unnegated). *)

let C4_MSKBYTE = prove
 (`!B j s. (if j < 12 /\
               (if j < 11 then ODD (B DIV 2 EXP (96 * s + 84 + j))
                else ~ODD (B DIV 2 EXP (96 * s + 84 + j)))
            then word 255 else word 0):byte =
           (if j < 11 then word (c4_digmsk B j s)
            else if j = 11 then word_not (word (c4_digmsk B j s))
            else word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c4_digmsk; c4_mskf; C4_DWIN_TOP] THEN
  ASM_CASES_TAC `j < 11` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[ARITH_RULE `j < 11 ==> j < 12`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `j = 11` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC WORD_REDUCE_CONV;
      ASM_SIMP_TAC[ARITH_RULE `~(j < 11) /\ ~(j = 11) ==> ~(j < 12)`]]]);;

let C4_VACC_CONV tm =
  match tm with
    Comb(Comb(Const("c4_vacc",_),f),n) when is_numeral n ->
      if dest_small_numeral n = 0 then REWR_CONV (CONJUNCT1 c4_vacc) tm
      else (RAND_CONV num_CONV THENC REWR_CONV (CONJUNCT2 c4_vacc)) tm
  | _ -> failwith "C4_VACC_CONV";;

let C4_DVEC_FINAL_TAC =
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV C4_VACC_CONV)) THEN
  REWRITE_TAC[c4_j16] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let ats = setify(find_terms (fun t ->
      match t with
        Comb(Const("word",_),a) ->
          (try let c = fst(dest_const(fst(strip_comb a))) in
               c = "c4_digidx" || c = "c4_digmsk"
           with Failure _ -> false)
      | _ -> false) w) in
    MAP_EVERY (fun (k,t) -> SPEC_TAC(t,mk_var("y"^string_of_int k,`:byte`)))
      (zip (0--(length ats - 1)) ats)) THEN
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST;;

(* The loop head and the jne are at offsets 0x40 and 0x238 of the routine. *)

let P384_JSCALARMULBASE_DIGITS = time prove
 (p384_jscalarmulbase_digits_goal,
  let exec = P384_JSCALARMULBASE_ROUTINES_EXEC in
  let pcoff k = mk_binop `(+):num->num->num` `pc:num`
                 (mk_small_numeral(c4_rel_digits + k)) in
  MAP_EVERY X_GEN_TAC [`out:int64`; `kb:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C4_DIGIDX_COMB; p384_comb_neg; p384_comb_top] THEN
  MP_TAC(SPEC `n:num` C4_COMB_B_BOUND) THEN
  SPEC_TAC(`p384_comb_b n`,`B:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`] THEN
  ENSURES_WHILE_PUP_TAC `12` (pcoff 0x40) (pcoff 0x238) c4_digits_inv THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[ARITH_RULE `~(12 = 0)`] THEN REPEAT CONJ_TAC THENL
   [(*** The loads of B and the clearing of the vectors ***)
    ENSURES_INIT_TAC "s0" THEN C4_BLOAD_TAC `s0:x86state` THEN
    X86_STEPS_TAC exec (1--18) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[c4_vacc; ADD_CLAUSES; EXP; DIV_1; WORD_ZX_0] THEN
    REWRITE_TAC[C4_WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];

    (*** One column: the four tables and the shift of B ***)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (C4_DTABLE_TAC exec) (0--3) THEN
    X86_STEPS_TAC exec (129--136) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN C4_DBODY_FINISH_TAC;

    (*** The loop back ***)
    REPEAT STRIP_TAC THEN X86_SIM_TAC exec (1--1);

    (*** The final shifts and stores ***)
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--26) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[C4_MSKBYTE] THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN C4_DVEC_FINAL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Byte k of num_of_bytelist l, the sum of the bytes of a number, and the    *)
(* lookups: the entry selected from the byte planes of table t by the index  *)
(* byte i is the x part (or y part, complemented under a 0xff mask byte) of  *)
(* entry i of table t.                                                       *)
(* ------------------------------------------------------------------------- *)

let C4_NUM_OF_BYTELIST_BYTE = prove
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

let C4_BYTES_SUM = prove
 (`!x n. nsum(0..n) (\b. ((x DIV 2 EXP (8 * b)) MOD 256) * 2 EXP (8 * b)) =
         x MOD 2 EXP (8 * (n + 1))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG] THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[LE_0] THEN
    REWRITE_TAC[ARITH_RULE `8 * (SUC n + 1) = 8 * (n + 1) + 8`; EXP_ADD] THEN
    REWRITE_TAC[MOD_MULT_MOD] THEN
    REWRITE_TAC[ARITH_RULE `SUC n = n + 1`; ARITH_RULE `2 EXP 8 = 256`] THEN
    ARITH_TAC]);;

let C4_J16_BYTE = prove
 (`!f j. j < 16 ==> (word_subword (c4_j16 f) (8 * j,8):byte) = f j`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[c4_j16] THEN CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[]);;

let C4_BYTES_SUM_384 =
  REWRITE_RULE[ARITH_RULE `8 * (47 + 1) = 384`]
   (SPEC `47` (SPEC `x:num` C4_BYTES_SUM));;

let C4_MOD256_LT = ARITH_RULE `!x. x MOD 256 < 256`;;

let C4_BYTES_COMPL_SUM = prove
 (`!v. v < 2 EXP 384
       ==> nsum(0..47) (\b. (255 - (v DIV 2 EXP (8 * b)) MOD 256) *
                            2 EXP (8 * b)) =
           2 EXP 384 - 1 - v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `v:num` (GEN `x:num` C4_BYTES_SUM_384)) THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  ABBREV_TAC
   `S = nsum(0..47) (\b. (255 - (v DIV 2 EXP (8 * b)) MOD 256) *
                         2 EXP (8 * b))` THEN
  SUBGOAL_THEN
   `S + nsum(0..47) (\b. ((v DIV 2 EXP (8 * b)) MOD 256) * 2 EXP (8 * b)) =
    2 EXP 384 - 1`
  MP_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[GSYM NSUM_ADD_NUMSEG] THEN
    TRANS_TAC EQ_TRANS `nsum(0..47) (\b. 255 * 2 EXP (8 * b))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM RIGHT_ADD_DISTRIB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(SPEC `v DIV 2 EXP (8 * i)` C4_MOD256_LT) THEN ARITH_TAC;
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV];
    UNDISCH_TAC `v < 2 EXP 384` THEN ARITH_TAC]);;

(* The lookup of entry e of table t from its byte planes (x and y parts). *)

let C4_PLANES_BYTE = prove
 (`!f t b e.
     t < 4 /\ b < 48 /\ e < 128
     ==> val(c4_pbyte (num_of_bytelist
                        (p384_comb_bplanes
                          (MAP f (SUB_LIST(128 * t,128) p384_comb_tab))))
                      b e) =
         (f (EL (128 * t + e) p384_comb_tab) DIV 2 EXP (8 * b)) MOD 256`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c4_pbyte] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) C4_NUM_OF_BYTELIST_BYTE o
    rand o rand o lhand o snd) THEN
  REWRITE_TAC[COMB4_ENTRY_LENGTH_BPLANES; LENGTH_MAP; LENGTH_SUB_LIST;
              COMB4_ENTRY_LENGTH_TAB] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `MIN 128 (512 - 128 * t) = 128` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[WORD_VAL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COMB4_ENTRY_EL_BPLANES_TAB o
    rand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let C4_SELX_ENTRY = prove
 (`!n t w.
     t < 4 /\ w < 12
     ==> c4_selx (num_of_bytelist
                   (p384_comb_bplanes
                     (MAP FST (SUB_LIST(128 * t,128) p384_comb_tab))))
                 (c4_j16 (\j. if j < 12 then word(p384_comb_idx n j t)
                              else word 0)) w =
         p384_comb_ent_x n w t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c4_selx; c4_ctlb] THEN
  ASM_SIMP_TAC[C4_J16_BYTE; ARITH_RULE `w < 12 ==> w < 16`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word(p384_comb_idx n w t):byte) = p384_comb_idx n w t`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`n:num`; `w:num`; `t:num`] P384_COMB_IDX_BOUND) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `nsum(0..47) (\b. ((FST(EL (128 * t + p384_comb_idx n w t) p384_comb_tab)
                       DIV 2 EXP (8 * b)) MOD 256) * 2 EXP (8 * b))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC C4_PLANES_BYTE THEN ASM_REWRITE_TAC[P384_COMB_IDX_BOUND] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[C4_BYTES_SUM_384; p384_comb_ent_x] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPEC `128 * t + p384_comb_idx n w t` P384_COMB_TAB_EL_REDUCED) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`n:num`; `w:num`; `t:num`] P384_COMB_IDX_BOUND) THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[p_384] THEN ARITH_TAC]]);;

let C4_SELV_ENTRY = prove
 (`!n t w.
     t < 4 /\ w < 12
     ==> c4_selv (num_of_bytelist
                   (p384_comb_bplanes
                     (MAP SND (SUB_LIST(128 * t,128) p384_comb_tab))))
                 (c4_j16 (\j. if j < 12 then word(p384_comb_idx n j t)
                              else word 0))
                 (c4_j16 (\j. if j < 12 /\ p384_comb_neg n j t
                              then word 255 else word 0)) w =
         p384_comb_ent_v n w t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c4_selv; c4_ctlb] THEN
  ASM_SIMP_TAC[C4_J16_BYTE; ARITH_RULE `w < 12 ==> w < 16`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word(p384_comb_idx n w t):byte) = p384_comb_idx n w t`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`n:num`; `w:num`; `t:num`] P384_COMB_IDX_BOUND) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `v = SND(EL (128 * t + p384_comb_idx n w t) p384_comb_tab)` THEN
  SUBGOAL_THEN `v < 2 EXP 384` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    MP_TAC(SPEC `128 * t + p384_comb_idx n w t` P384_COMB_TAB_EL_REDUCED) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`n:num`; `w:num`; `t:num`] P384_COMB_IDX_BOUND) THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[p_384] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b < 48
        ==> val(c4_pbyte (num_of_bytelist
                          (p384_comb_bplanes
                            (MAP SND (SUB_LIST(128 * t,128) p384_comb_tab))))
                         b (p384_comb_idx n w t)) =
            (v DIV 2 EXP (8 * b)) MOD 256`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "v" THEN
    MATCH_MP_TAC C4_PLANES_BYTE THEN ASM_REWRITE_TAC[P384_COMB_IDX_BOUND];
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_ent_v] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_XOR_0] THENL
   [TRANS_TAC EQ_TRANS
     `nsum(0..47) (\b. (255 - (v DIV 2 EXP (8 * b)) MOD 256) * 2 EXP (8 * b))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[WORD_BLAST `word_xor (x:byte) (word 255) = word_not x`] THEN
      REWRITE_TAC[VAL_WORD_NOT; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[C4_BYTES_COMPL_SUM]];
    TRANS_TAC EQ_TRANS
     `nsum(0..47) (\b. ((v DIV 2 EXP (8 * b)) MOD 256) * 2 EXP (8 * b))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[C4_BYTES_SUM_384; MOD_LT]]]);;

let C4_CTL_DIGITS_BOUND = prove
 (`!n t j. j < 16
           ==> c4_ctlb (c4_j16 (\j. if j < 12 then word(p384_comb_idx n j t)
                                    else word 0)) j < 128`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c4_ctlb] THEN
  ASM_SIMP_TAC[C4_J16_BYTE] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VAL_WORD_0; VAL_WORD; DIMINDEX_8; ARITH] THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `t:num`] P384_COMB_IDX_BOUND) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The table data: the 8 byte-plane groups (x parts of tables 0..3, then the *)
(* y parts) and the 240 constant bytes (the vpshufb controls K_g, 0x70 x 32, *)
(* the transposition shuffle SHUF3 twice and H2), and the reads they give.   *)
(* ------------------------------------------------------------------------- *)

let c4_table_groups_tm =
  let mk f s =
    vsubst [mk_small_numeral(128 * s),`k:num`; f,`f:num#num->num`]
     `p384_comb_bplanes (MAP f (SUB_LIST(k,128) p384_comb_tab))` in
  mk_list(map (mk `FST:num#num->num`) (0--3) @
          map (mk `SND:num#num->num`) (0--3), `:byte list`);;

let c4_table_consts_tm =
  let rec drop n l = if n = 0 then l else drop (n - 1) (tl l) in
  mk_list(drop 49152
          (dest_list(rhs(concl p384_jscalarmulbase_table_data))),
          `:byte`);;

let P384_JSCALARMULBASE_TABLE_SPLIT = time prove
 (mk_eq(`p384_jscalarmulbase_table_data`,
        mk_comb(mk_comb(`APPEND:byte list->byte list->byte list`,
                        mk_comb(`p384_comb_lconcat:(byte list)list->byte list`,
                                c4_table_groups_tm)),
                c4_table_consts_tm)),
  CONV_TAC(RAND_CONV(LAND_CONV(RAND_CONV(COMB4_ENTRY_LIST_ELS_CONV
                                         COMB4_ENTRY_BPLANES_CONV) THENC
                               COMB4_ENTRY_CONCAT_CONV) THENC
                     COMB4_ENTRY_APPEND_CONV)) THEN
  REWRITE_TAC[p384_jscalarmulbase_table_data]);;

let C4_READ_BYTES_SUB = prove
 (`!(a:int64) k m N Z s.
        read (memory :> bytes(a,N)) s = Z /\ k + m <= N
        ==> read (memory :> bytes(word_add a (word k),m)) s =
            (Z DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let c4_table_reads_tm =
  let addr k = if k = 0 then `word tables:int64`
               else mk_comb(mk_comb(`word_add:int64->int64->int64`,
                                    `word tables:int64`),
                            mk_comb(`word:num->int64`,mk_small_numeral k)) in
  let grp g gt = subst [addr(6144 * g),`a:int64`; gt,`l:byte list`]
    `read (memory :> bytes(a,6144)) s = num_of_bytelist l` in
  list_mk_conj
   (map2 grp (0--7) (dest_list c4_table_groups_tm) @
    [`read (memory :> bytes(word_add (word tables) (word 49152),192)) s =
      c4_kconsts`;
     `read (memory :> bytes(word_add (word tables) (word 49344),8 * 6)) s =
      p384_comb_h2`]);;

let P384_JSCALARMULBASE_TABLE_READS = time prove
 (mk_forall(`s:x86state`,mk_forall(`tables:num`,
   mk_imp(`bytes_loaded s (word tables) p384_jscalarmulbase_table_data`,
          c4_table_reads_tm))),
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[P384_JSCALARMULBASE_TABLE_SPLIT] THEN
  REWRITE_TAC[p384_comb_lconcat; GSYM APPEND_ASSOC; APPEND_NIL;
              APPEND] THEN
  REWRITE_TAC[bytes_loaded_append] THEN
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH_APPEND; COMB4_ENTRY_LENGTH_BPLANES; LENGTH_MAP;
              LENGTH_SUB_LIST; COMB4_ENTRY_LENGTH_TAB] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `240`)) (concl th))) THEN
  CONV_TAC(LAND_CONV(RAND_CONV(REWRITE_CONV[num_of_bytelist] THENC
     DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV))) THEN
  DISCH_TAC THEN
  W(fun (asl,w) ->
     let th = snd(find (fun (_,th) -> can (find_term ((=) `240`)) (concl th))
                       asl) in
     let inst k m =
       MATCH_MP C4_READ_BYTES_SUB
        (CONJ th (ARITH_RULE(subst [mk_small_numeral k,`k:num`;
                                    mk_small_numeral m,`m:num`]
                                   `k + m <= 240`))) in
     MP_TAC(inst 0 192) THEN MP_TAC(inst 192 48)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[c4_kconsts; p384_comb_h2]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main code, from pc + 0x11 (after the pushes and the    *)
(* frame allocation) to pc + 0x3fb. The main code runs with RSP =            *)
(* stackpointer + 1952; the routines use the 1952 bytes below. Frame (from   *)
(* the main RSP): res at 0, the flip mask at 8, B at 16, the indices and     *)
(* masks of the lookups at 64 and 128, the state at 192 and the entries at   *)
(* 432 (entry (j,t) at 432 + 1152 * t + 96 * j, x then y at + 48).           *)
(* ------------------------------------------------------------------------- *)

(* The intermediate assertions: after the reduction k = n MOD n_384 (at
   pc + 0x89) and after B is stored (at pc + 0x13a). *)

let c4_frame_rd =
 [`read RSP s = word_add stackpointer (word 1952)`;
  `read (memory :> bytes64 (word_add stackpointer (word 1952))) s = res`];;

let c4_init_a = mk_abs(`s:x86state`, list_mk_conj
  (conjuncts c4_table_reads_tm @ c4_frame_rd @
   [`bignum_of_wordlist [read R8 s; read R9 s; read R10 s; read R11 s;
                         read R12 s; read R13 s] = n MOD n_384`]));;

let c4_flip_rd =
 `read (memory :> bytes64 (word_add stackpointer (word 1960))) s =
  (if p384_comb_flip n then word 18446744073709551615 else word 0)`;;

let c4_init_b = mk_abs(`s:x86state`, list_mk_conj
  (conjuncts c4_table_reads_tm @ c4_frame_rd @
   [c4_flip_rd;
    `read (memory :> bytes(word_add stackpointer (word 1968),8 * 6)) s =
     p384_comb_b n`]));;

let C4_INIT_A_TAC =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P384_JSCALARMULBASE_TABLE_READS) THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 6)) s0` THEN
  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_EXEC [15;17;19;20;21;22] (1--28) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `carry_s22 <=> n < n_384` SUBST_ALL_TAC THENL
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

let C4_ABBREV_REGS_TAC p =
  MAP_EVERY (fun (k,r) ->
    ABBREV_TAC(mk_eq(mk_var(p^string_of_int k,`:int64`),
      list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                   [r;`s0:x86state`]))))
   [0,`R8`; 1,`R9`; 2,`R10`; 3,`R11`; 4,`R12`; 5,`R13`];;

(* B = K DIV 2 + 2^383 from the words of K, and the parity of K. *)

let C4_SHIFT1_BTS = prove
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

let C4_EVEN_WORD = prove
 (`!(f0:int64) l.
     EVEN(bignum_of_wordlist (CONS f0 l)) <=> ~bit 0 f0`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
  REWRITE_TAC[BIT_LSB; NOT_ODD]);;

let C4_INIT_B_TAC =
  ENSURES_INIT_TAC "s0" THEN C4_ABBREV_REGS_TAC "k_" THEN
  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_EXEC [2;4;6;8;10;12] (1--37) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[C4_SHIFT1_BTS] THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_NOT; DIMINDEX_32;
              DIMINDEX_64; ARITH] THEN
  SUBGOAL_THEN `p384_comb_flip n <=> ~bit 0 (k_0:int64)` SUBST1_TAC THENL
   [REWRITE_TAC[p384_comb_flip] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `n MOD n_384`)) THEN
    REWRITE_TAC[C4_EVEN_WORD];
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_b; p384_comb_kodd] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n MOD n_384`)) THEN
  REWRITE_TAC[C4_EVEN_WORD] THEN
  SUBGOAL_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5] < n_384`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_384] THEN ARITH_TAC; ALL_TAC] THEN
  BOOL_CASES_TAC `bit 0 (k_0:int64)` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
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
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
   `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5] < n_384`] THEN
  REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

(* The calls of the local routines from the main code: the routines blob is
   at offset 1037 of the trimmed code. *)

let C4_MAIN_CALL_TAC th ilist n =
  X86_SUBROUTINE_SIM_TAC
   (SPECL [`pc:num`; `tables:num`] p384_jscalarmulbase_tmc,
    P384_JSCALARMULBASE_EXEC,1037,p384_jscalarmulbase_routines_mc,th)
   ilist n;;

let c4_rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                              r),`s:x86state`);;

let c4_call_tail =
  [`pc + 1037`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let C4_DIGITS_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P384_JSCALARMULBASE_DIGITS;;

let c4_digits_ilist = [c4_rd `RDI`; c4_rd `RSI`; `n:num`] @ c4_call_tail;;

let c4_lookup_ilist =
  [c4_rd `RDI`; c4_rd `RSI`; c4_rd `RDX`; c4_rd `RCX`; c4_rd `R8`;
   `read (memory :> bytes(read RSI s,6144)) s`;
   `read (memory :> bytes(word_add (read RSI s) (word 24576),6144)) s`;
   `read (memory :> bytes128 (read RDX s)) s`;
   `read (memory :> bytes128 (read RCX s)) s`] @ c4_call_tail;;

(* Instances of a quantified postcondition !k. k < m ==> P k, with the
   addresses normalized. *)

let C4_INSTANCES_TAC m =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && is_imp(snd(dest_forall c)) &&
       lhand(snd(dest_forall c)) =
       mk_binop `(<):num->num->bool` (fst(dest_forall c)) (mk_small_numeral m)
    then
      MAP_EVERY (fun k ->
        STRIP_ASSUME_TAC
         (CONV_RULE(NUM_REDUCE_CONV THENC
                    ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
           (REWRITE_RULE[WORD_ADD_0]
             (MP (SPEC (mk_small_numeral k) th)
                 (ARITH_RULE(mk_binop `(<):num->num->bool`
                    (mk_small_numeral k) (mk_small_numeral m)))))))
       (0--(m-1))
    else NO_TAC);;

(* After a lookup for table t: the 24 entries, as reads of 8 * 6 bytes. *)

let C4_LOOKUP_POST_TAC t =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && can (find_term ((=) `c4_selx`)) c then
      let tn = mk_small_numeral t in
      let ths = map (fun w ->
        let wn = mk_small_numeral w in
        let lt12 = ARITH_RULE(mk_binop `(<):num->num->bool` wn `12`) in
        let pre = CONJ (ARITH_RULE(mk_binop `(<):num->num->bool` tn `4`)) lt12 in
        let inst = CONV_RULE NUM_REDUCE_CONV (MP (SPEC wn th) lt12) in
        let ex = CONV_RULE (LAND_CONV NUM_REDUCE_CONV)
                  (MP (SPECL [`n:num`; tn; wn] C4_SELX_ENTRY) pre)
        and ev = CONV_RULE (LAND_CONV NUM_REDUCE_CONV)
                  (MP (SPECL [`n:num`; tn; wn] C4_SELV_ENTRY) pre) in
        REWRITE_RULE[ex; ev; SYM(NUM_REDUCE_CONV `8 * 6`)] inst) (0--11) in
      MAP_EVERY STRIP_ASSUME_TAC ths
    else NO_TAC);;

(* The assertion before the column computations (at pc + 0x1ec). *)

let c4_entry_facts =
  flat(map (fun t -> flat(map (fun j ->
     let a = 2384 + 1152 * t + 96 * j in
     let sb a = subst [mk_small_numeral a,`a:num`; mk_small_numeral j,`j:num`;
                       mk_small_numeral t,`t:num`] in
     [sb a `read (memory :> bytes(word_add stackpointer (word a),8 * 6)) s =
            p384_comb_ent_x n j t`;
      sb (a + 48)
            `read (memory :> bytes(word_add stackpointer (word a),8 * 6)) s =
            p384_comb_ent_v n j t`]) (0--11))) (0--3));;

let c4_h2_rd =
  `read (memory :> bytes(word_add (word tables) (word 49344),8 * 6)) s =
   p384_comb_h2`;;

let c4_mid_b = mk_abs(`s:x86state`, list_mk_conj(
   [c4_h2_rd; `read R15 s = word tables`] @ c4_frame_rd @ [c4_flip_rd] @
   c4_entry_facts));;

let C4_LOOKUPS_TAC =
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun t ->
    ASSUME_TAC(SPECL [`n:num`; mk_small_numeral t] C4_CTL_DIGITS_BOUND))
   (0--3) THEN
  X86_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--3) THEN
  C4_MAIN_CALL_TAC C4_DIGITS_TH c4_digits_ilist 4 THEN
  C4_INSTANCES_TAC 4 THEN
  X86_STEPS_TAC P384_JSCALARMULBASE_EXEC [5] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read R15 s5`)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun t ->
    let k = 5 + 7 * t in
    X86_STEPS_TAC P384_JSCALARMULBASE_EXEC ((k+1)--(k+6)) THEN
    C4_MAIN_CALL_TAC P384_JSCALARMULBASE_LOOKUP c4_lookup_ilist (k+7) THEN
    C4_LOOKUP_POST_TAC t) (0--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The column computations: begin, the 11 columns and last, with the state
   p384_comb_st n i threaded through names xU_i, yU_i, xV_i, yV_i, W_i for
   the reads of the state. *)

let C4_BEGIN_TH = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P384_JSCALARMULBASE_BEGIN;;
let C4_COLUMN_TH = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P384_JSCALARMULBASE_COLUMN;;
let C4_LAST_TH = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P384_JSCALARMULBASE_LAST;;

let c4_ent j t =
  let jn = mk_small_numeral j and tn = mk_small_numeral t in
  [list_mk_comb(`p384_comb_ent_x`,[`n:num`; jn; tn]);
   list_mk_comb(`p384_comb_ent_v`,[`n:num`; jn; tn])];;

let c4_state_vars i =
  map (fun s -> mk_var(s^"_"^string_of_int i,`:num`))
      ["xU"; "yU"; "xV"; "yV"; "W"];;

let c4_begin_ilist =
  [c4_rd `RDI`; c4_rd `RSI`; c4_rd `RDX`] @
  flat(map (c4_ent 11) (0--3)) @ c4_call_tail;;

let c4_column_ilist i =
  [c4_rd `RDI`; c4_rd `RSI`; c4_rd `RDX`] @ c4_state_vars i @
  flat(map (c4_ent (10 - i)) (0--3)) @ c4_call_tail;;

let c4_last_ilist =
  [c4_rd `RDI`; c4_rd `RSI`] @ c4_state_vars 11 @ c4_call_tail;;

(* The bounds of the 8 entries of column j. *)

let C4_ENT_BOUNDS_TAC j =
  MAP_EVERY (fun t ->
    STRIP_ASSUME_TAC
     (MP (SPECL [`n:num`; mk_small_numeral j; mk_small_numeral t]
                P384_COMB_ENT_BOUNDS)
         (ARITH_RULE(mk_binop `(<):num->num->bool` (mk_small_numeral t) `4`))))
   (0--3);;

(* From |- p384_comb_st n k = (&r0,...,&r4) with r the state reads: name the
   reads and add the state fact and the bounds. *)

let C4_NAME_STATE_TAC k sth =
  let rs = map rand (c4_tuple_list(rhs(concl sth))) in
  let vs = c4_state_vars k in
  MAP_EVERY (fun (v,r) -> ABBREV_TAC(mk_eq(v,r))) (zip vs rs) THEN
  (fun (asl,w) ->
     let eqs = map (fun r -> snd(find (fun (_,th) ->
                 is_eq(concl th) && lhs(concl th) = r) asl)) rs in
     ASSUME_TAC(REWRITE_RULE eqs sth) (asl,w)) THEN
  SUBGOAL_THEN
   (list_mk_conj(map (fun v -> mk_binop `(<):num->num->bool` v `p_384`) vs))
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; mk_small_numeral k] P384_COMB_ST_NUM) THEN
    ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let c4_is_app name th =
  let c = concl th in
  is_eq c &&
  (try fst(dest_const(fst(strip_comb(lhs c)))) = name with Failure _ -> false);;

let C4_BEGIN_STATE_TAC =
  FIRST_X_ASSUM(fun b0 ->
    if c4_is_app "p384_comb_begin0" b0 then
      let th = MATCH_MP P384_COMB_ST_0_BEGIN b0 in
      FIRST_X_ASSUM(fun b1 ->
        if c4_is_app "p384_comb_begin1" b1 && lhs(concl b1) = rhs(concl th)
        then C4_NAME_STATE_TAC 0 (TRANS th b1) else NO_TAC)
    else NO_TAC);;

let C4_COLUMN_STATE_TAC i =
  FIRST_ASSUM(fun sth ->
    if is_eq(concl sth) &&
       lhs(concl sth) = list_mk_comb(`p384_comb_st`,[`n:num`; mk_small_numeral i])
    then
      let cth = CONV_RULE(RAND_CONV(DEPTH_CONV NUM_SUB_CONV))
                 (MATCH_MP P384_COMB_CROSS_ST sth) in
      FIRST_X_ASSUM(fun s0 ->
        if c4_is_app "p384_comb_stage0" s0 && lhs(concl s0) = rhs(concl cth)
        then
          let sth1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_SUC_CONV))
                      (MATCH_MP P384_COMB_ST_SUC (TRANS cth s0)) in
          FIRST_X_ASSUM(fun s1 ->
            if c4_is_app "p384_comb_stage1" s1 &&
               lhs(concl s1) = rhs(concl sth1)
            then C4_NAME_STATE_TAC (i + 1) (TRANS sth1 s1) else NO_TAC)
        else NO_TAC)
    else NO_TAC);;

(* The outputs of last, and the final negation of y. *)

let C4_NAME_LAST_TAC =
  FIRST_X_ASSUM(fun lth ->
    if c4_is_app "p384_comb_last" lth then
      let rs = map rand (c4_tuple_list(rhs(concl lth))) in
      let vs = [`xr:num`; `yr:num`; `zr:num`] in
      MAP_EVERY (fun (v,r) -> ABBREV_TAC(mk_eq(v,r))) (zip vs rs) THEN
      (fun (asl,w) ->
        let eqs = map (fun r -> snd(find (fun (_,th) ->
                    is_eq(concl th) && lhs(concl th) = r) asl)) rs in
        ASSUME_TAC(REWRITE_RULE eqs lth) (asl,w))
    else NO_TAC);;

let C4_WORD_AND_ONES = prove
 (`!x:int64. word_and x (word 18446744073709551615) = x`,
  CONV_TAC WORD_BLAST);;

let C4_TAIL_TAC =
  REWRITE_TAC[bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `yr < p_384` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&xU_11:int`; `&yU_11:int`; `&xV_11:int`; `&yV_11:int`;
                  `&W_11:int`] P384_COMB_LAST_NUM) THEN
    ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `&xU_11:int`; `&yU_11:int`; `&xV_11:int`;
                `&yV_11:int`; `&W_11:int`; `xr:num`; `yr:num`; `zr:num`]
               P384_COMB_RESULT_NUM) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  ASM_CASES_TAC `p384_comb_flip n` THEN
  ASM_REWRITE_TAC[WORD_AND_0; C4_WORD_AND_ONES; VAL_WORD_0; VAL_EQ_0;
                  WORD_NEG_EQ_0; WORD_BITVAL_EQ_0; COND_SWAP] THEN
  REWRITE_TAC[WORD_OR_EQ_0; GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[y_0; y_1; y_2; y_3; y_4; y_5]:int64 list`
              BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  ASM_CASES_TAC `yr = 0` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
  EXISTS_TAC `2 EXP 384` THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `yr < p_384` THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `yr:num` &&
    lhs(concl th) = `bignum_of_wordlist [y_0; y_1; y_2; y_3; y_4; y_5]`)) THEN
  REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

(* The proof of the main code. *)

let C4_CHAINS_TAIL_TAC =
  ENSURES_INIT_TAC "s0" THEN C4_ENT_BOUNDS_TAC 11 THEN
  X86_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--4) THEN
  C4_MAIN_CALL_TAC C4_BEGIN_TH c4_begin_ilist 5 THEN
  C4_BEGIN_STATE_TAC THEN
  MAP_EVERY (fun i ->
    let b = 5 + 5 * i in
    C4_ENT_BOUNDS_TAC (10 - i) THEN
    X86_STEPS_TAC P384_JSCALARMULBASE_EXEC ((b+1)--(b+4)) THEN
    C4_MAIN_CALL_TAC C4_COLUMN_TH (c4_column_ilist i) (b+5) THEN
    C4_COLUMN_STATE_TAC i) (0--10) THEN
  X86_STEPS_TAC P384_JSCALARMULBASE_EXEC (61--63) THEN
  C4_MAIN_CALL_TAC C4_LAST_TH c4_last_ilist 64 THEN
  C4_NAME_LAST_TAC THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes (word_add res (word 48),8 * 6)) s64` THEN
  X86_ACCSTEPS_TAC P384_JSCALARMULBASE_EXEC [82;84;86;88;90;92] (65--105) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  C4_TAIL_TAC;;

let P384_JSCALARMULBASE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        riprel32_within_bounds tables (pc + 336) /\
        ALL (nonoverlapping (stackpointer,7000))
            [(word pc,10510); (word tables,49392); (res,144); (scalar,48)] /\
        ALL (nonoverlapping (res,144)) [(word pc,10510)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p384_jscalarmulbase_tmc pc tables) /\
                  read RIP s = word(pc + 0x11) /\
                  bytes_loaded s (word tables)
                    p384_jscalarmulbase_table_data /\
                  read RSP s = word_add stackpointer (word 1952) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read RIP s = word (pc + 0x3fb) /\
                  represents_plain_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,7000)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS] THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_SEQUENCE_TAC `pc + 0x89` c4_init_a THEN CONJ_TAC THENL
   [C4_INIT_A_TAC; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x13a` c4_init_b THEN CONJ_TAC THENL
   [C4_INIT_B_TAC; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x1ec` c4_mid_b THEN CONJ_TAC THENL
   [C4_LOOKUPS_TAC; C4_CHAINS_TAIL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

(* The standard ABI subroutine theorem, first with the precise SIMD frame
   that the Windows wrapper needs, as it saves only xmm6-xmm15. *)

let p384_jscalarmulbase_noibt_goal =
 `!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 336) /\
    ALL (nonoverlapping (word_sub stackpointer (word 7048),7048))
        [(word pc,LENGTH (p384_jscalarmulbase_tmc pc tables));
         (word tables,49392); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_jscalarmulbase_tmc pc tables));
         (word_sub stackpointer (word 7048),7056)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmulbase_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_plain_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :>
                     bytes(word_sub stackpointer (word 7048),7048)])`;;

let P384_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA = time prove
 (hmb_simd_frame 15 p384_jscalarmulbase_noibt_goal,
  REWRITE_TAC[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_JSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULBASE_EXEC]
    P384_JSCALARMULBASE_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 7048);;

let P384_JSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT = time prove
 (p384_jscalarmulbase_noibt_goal,
  HMB_FRAME_WEAKEN_TAC P384_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA);;

(* Bridge equation relating the IBT mc to the trimmed mc, for ADD_IBT_RULE
   on these relocatable (pc- and table-parametrized) mcs. *)

let P384_JSCALARMULBASE_MC_BRIDGE = prove
 (`!pc tables. p384_jscalarmulbase_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_jscalarmulbase_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_jscalarmulbase_mc;
              p384_jscalarmulbase_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &336:int = &pc + &340`]);;

let LENGTH_P384_JSCALARMULBASE_MC = prove
 (`!pc tables. LENGTH (p384_jscalarmulbase_mc pc tables) = 10514`,
  REWRITE_TAC[P384_JSCALARMULBASE_MC_BRIDGE; LENGTH_APPEND; LENGTH;
              fst P384_JSCALARMULBASE_EXEC] THEN ARITH_TAC);;

let P384_JSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 340) /\
    ALL (nonoverlapping (word_sub stackpointer (word 7048),7048))
        [(word pc,LENGTH (p384_jscalarmulbase_mc pc tables));
         (word tables,49392); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_jscalarmulbase_mc pc tables));
         (word_sub stackpointer (word 7048),7056)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmulbase_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_plain_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 7048),7048)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

(* The Windows entry prepends an ABI dispatcher to the standard ABI body:
   it saves rdi, rsi and xmm6-xmm15, calls the standard code and restores
   them. *)

let p384_jscalarmulbase_windows_mc,_ =
  define_assert_relocs_from_elf
    "p384_jscalarmulbase_windows_mc"
    "x86/p384/p384_jscalarmulbase.obj"
    (fun b ADDR -> p384_jscalarmulbase_body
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

let p384_jscalarmulbase_windows_tmc =
  define_trimmed "p384_jscalarmulbase_windows_tmc"
                 p384_jscalarmulbase_windows_mc;;

let WINDOWS_P384_JSCALARMULBASE_EXEC =
  X86_MK_EXEC_RULE p384_jscalarmulbase_windows_tmc;;

let P384_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 492) /\
    ALL (nonoverlapping (word_sub stackpointer (word 7240),7240))
        [(word pc,LENGTH (p384_jscalarmulbase_windows_tmc pc tables));
         (word tables,49392); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_jscalarmulbase_windows_tmc pc tables));
         (word_sub stackpointer (word 7240),7248)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmulbase_windows_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_plain_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :>
                     bytes(word_sub stackpointer (word 7240),7240)])`,
  HMB_WINDOWS_CORRECT_TAC
   (p384_jscalarmulbase_windows_tmc,
    WINDOWS_P384_JSCALARMULBASE_EXEC)
   (p384_jscalarmulbase_tmc,P384_JSCALARMULBASE_EXEC,
    P384_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA)
   P384_JSCALARMULBASE_BYTES_LOADED_DATA 7240 (15,0x9c,17,31));;

let P384_JSCALARMULBASE_WINDOWS_MC_BRIDGE = prove
 (`!pc tables. p384_jscalarmulbase_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_jscalarmulbase_windows_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_jscalarmulbase_windows_mc;
              p384_jscalarmulbase_windows_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &492:int = &pc + &496`]);;

let LENGTH_P384_JSCALARMULBASE_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH (p384_jscalarmulbase_windows_mc pc tables) = 10670`,
  REWRITE_TAC[P384_JSCALARMULBASE_WINDOWS_MC_BRIDGE; LENGTH_APPEND;
              LENGTH; fst WINDOWS_P384_JSCALARMULBASE_EXEC] THEN
  ARITH_TAC);;

let P384_JSCALARMULBASE_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 496) /\
    ALL (nonoverlapping (word_sub stackpointer (word 7240),7240))
        [(word pc,LENGTH (p384_jscalarmulbase_windows_mc pc tables));
         (word tables,49392); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_jscalarmulbase_windows_mc pc tables));
         (word_sub stackpointer (word 7240),7248)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmulbase_windows_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_plain_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :>
                     bytes(word_sub stackpointer (word 7240),7240)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

(* The field operations: the cores of the local nadd and dot and of the
   local copy of bignum_half_p384 (which has no safety theorem of its own),
   then the forms with the return (the "call" forms used by the column
   routines), sharpened to exclude the SIMD registers as for correctness. *)

let c4_nadd_spec,c4_nadd_pub = mk_safety_spec ~keep_maychanges:true
    (assoc "bignum_add_p384" subroutine_signatures)
    P384_JSCALARMULBASE_NADD_CORE P384_JSCALARMULBASE_NADD_EXEC;;

let P384_JSCALARMULBASE_NADD_CORE_SAFE = time prove
 (c4_nadd_spec,
  PROVE_SAFETY_SPEC_TAC ~public_vars:c4_nadd_pub
    P384_JSCALARMULBASE_NADD_EXEC);;

let c4_half_spec,c4_half_pub = mk_safety_spec ~keep_maychanges:true
    (assoc "bignum_half_p384" subroutine_signatures)
    BIGNUM_HALF_P384_CORRECT BIGNUM_HALF_P384_EXEC;;

let P384_JSCALARMULBASE_HALF_CORE_SAFE = time prove
 (c4_half_spec,
  PROVE_SAFETY_SPEC_TAC ~public_vars:c4_half_pub BIGNUM_HALF_P384_EXEC);;

let c4_dot_signature =
  ([("z", "uint64_t[static 6]", "false");
    ("x", "uint64_t[static 6]", "true");
    ("y", "uint64_t[static 6]", "true");
    ("u", "uint64_t[static 6]", "true");
    ("v", "uint64_t[static 6]", "true")],
   "void",
   [("x", "6", 8); ("y", "6", 8); ("u", "6", 8); ("v", "6", 8)],
   [("z", "6", 8)],
   []);;

let c4_dot_spec,c4_dot_pub = mk_safety_spec ~keep_maychanges:true
    c4_dot_signature P384_JSCALARMULBASE_DOT_CORE P384_JSCALARMULBASE_DOT_EXEC;;

let P384_JSCALARMULBASE_DOT_CORE_SAFE = time prove
 (c4_dot_spec,
  PROVE_SAFETY_SPEC_TAC ~public_vars:c4_dot_pub P384_JSCALARMULBASE_DOT_EXEC);;

let C4_SHARP_STACK_SAFE noibtth (tmc,safeth,stk) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_STACK_TAC tmc safeth
      `[RBX; RBP; R12; R13; R14; R15]` stk THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

let C4_SHARP_NOSTACK_SAFE stmt (tmc,safeth) =
  X86_SIMD_SHARPEN_RULE (ASSUME stmt)
   (X86_PROMOTE_RETURN_NOSTACK_TAC tmc safeth THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The form with the return of a field operation without a stack frame,
   with output z and inputs xs, for the code mc. *)

let c4_nostack_call_safe_stmt mc xs =
  let v s = mk_var(s,`:int64`) in
  let args = map v ("z"::xs) and pub = map v (xs @ ["z"]) in
  let fty = itlist (fun _ t -> mk_fun_ty `:int64` t) pub
             `:num->int64->int64->(uarch_event)list` in
  let fev = mk_var("f_events",fty) in
  let rd = mk_list(map (fun x -> mk_pair(x,`48`)) pub @
                   [`stackpointer:int64,8`],`:int64#num`) in
  let tm = subst [mc,`mc:byte list`;
                  mk_list(args,`:int64`),`args:int64 list`;
                  list_mk_comb(fev,pub @ [`pc:num`; `stackpointer:int64`;
                                          `returnaddress:int64`]),
                  `fev:(uarch_event)list`;
                  rd,`rd:(int64#num)list`]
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
             memaccess_inbounds e2 rd [z,48]))
     (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bignum(z,6)])` in
  let ant = subst [mc,`mc:byte list`]
   `nonoverlapping (word pc:int64,LENGTH (mc:byte list)) (z:int64,8 * 6) /\
    nonoverlapping (stackpointer:int64,8) (z,8 * 6)` in
  mk_exists(fev,list_mk_forall(`e:(uarch_event)list`::args @
     [`pc:num`; `stackpointer:int64`; `returnaddress:int64`],
     mk_imp(ant,tm)));;

let C4_MUL_SAFE_TH = C4_SHARP_STACK_SAFE BIGNUM_MUL_P384_NOIBT_SUBROUTINE_SAFE
  (bignum_mul_p384_tmc,BIGNUM_MUL_P384_SAFE,96);;
let C4_SQR_SAFE_TH = C4_SHARP_STACK_SAFE BIGNUM_SQR_P384_NOIBT_SUBROUTINE_SAFE
  (bignum_sqr_p384_tmc,BIGNUM_SQR_P384_SAFE,96);;
let C4_ADD_SAFE_TH = C4_SHARP_NOSTACK_SAFE
  (c4_nostack_call_safe_stmt `bignum_add_p384_tmc` ["x"; "y"])
  (bignum_add_p384_tmc,BIGNUM_ADD_P384_SAFE);;
let C4_SUB_SAFE_TH = C4_SHARP_NOSTACK_SAFE
  (c4_nostack_call_safe_stmt `bignum_sub_p384_tmc` ["x"; "y"])
  (bignum_sub_p384_tmc,BIGNUM_SUB_P384_SAFE);;
let C4_HALF_SAFE_TH = C4_SHARP_NOSTACK_SAFE
  (c4_nostack_call_safe_stmt `bignum_half_p384_tmc` ["x"])
  (bignum_half_p384_tmc,P384_JSCALARMULBASE_HALF_CORE_SAFE);;
let C4_NADD_SAFE_TH = C4_SHARP_NOSTACK_SAFE
  (c4_nostack_call_safe_stmt `p384_jscalarmulbase_nadd_mc` ["x"; "y"])
  (p384_jscalarmulbase_nadd_mc,P384_JSCALARMULBASE_NADD_CORE_SAFE);;

let P384_JSCALARMULBASE_DOT_CALL_SAFE = time prove
 (`exists f_events.
    forall e z x y u v pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 208),216))
            [(word pc,LENGTH p384_jscalarmulbase_dot_mc);
             (x,8 * 6); (y,8 * 6); (u,8 * 6); (v,8 * 6)] /\
        ALL (nonoverlapping (z,8 * 6))
            [(word pc,LENGTH p384_jscalarmulbase_dot_mc);
             (word_sub stackpointer (word 208),216)]
        ==> ensures x86
            (\s. bytes_loaded s (word pc) p384_jscalarmulbase_dot_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; x; y; u; v] s /\
                 read events s = e)
            (\s. read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x y u v z pc
                             (word_sub stackpointer (word 208)) returnaddress /\
                      memaccess_inbounds e2
                       [x,48; y,48; u,48; v,48; z,48;
                        word_sub stackpointer (word 208),216]
                       [z,48; word_sub stackpointer (word 208),208]))
            (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [memory :> bytes(z,8 * 6);
                        memory :> bytes(word_sub stackpointer (word 208),208)])`,
  X86_PROMOTE_RETURN_STACK_TAC p384_jscalarmulbase_dot_mc
    P384_JSCALARMULBASE_DOT_CORE_SAFE
    `[RBX; RBP; R12; R13; R14; R15]` 208 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let C4_DOT_SAFE_TH = C4_SHARP_STACK_SAFE P384_JSCALARMULBASE_DOT_CALL_SAFE
  (p384_jscalarmulbase_dot_mc,P384_JSCALARMULBASE_DOT_CORE_SAFE,208);;

(* The column routines: simulated instruction by instruction from the entry
   to the return, the calls of the field operations by their safety
   theorems (as CB_SAFE_ROUTINE_TAC does for the old local routines). *)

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
  [c4_rel_mul,bignum_mul_p384_tmc,C4_MUL_SAFE_TH,"H_MUL_SAFE",a3;
   c4_rel_sqr,bignum_sqr_p384_tmc,C4_SQR_SAFE_TH,"H_SQR_SAFE",a2;
   c4_rel_add,bignum_add_p384_tmc,C4_ADD_SAFE_TH,"H_ADD_SAFE",a3;
   c4_rel_sub,bignum_sub_p384_tmc,C4_SUB_SAFE_TH,"H_SUB_SAFE",a3;
   c4_rel_half,bignum_half_p384_tmc,C4_HALF_SAFE_TH,"H_HALF_SAFE",a2;
   c4_rel_nadd,p384_jscalarmulbase_nadd_mc,C4_NADD_SAFE_TH,"H_NADD_SAFE",a3;
   c4_rel_dot,p384_jscalarmulbase_dot_mc,C4_DOT_SAFE_TH,"H_DOT_SAFE",
   a3 @ [rd `RCX`; rd `R8`]];;

(* The proof for a routine of the blob with C arguments argv (all public),
   the frame size below the return address, and the callees used. *)

let C4_SAFE_ROUTINE_TAC argv frame callees =
  let mc = p384_jscalarmulbase_routines_mc
  and exec = P384_JSCALARMULBASE_ROUTINES_EXEC in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let allowed = argv @ [`pc:num`; `stackpointer:int64`; `returnaddress:int64`] in
  let calls = map (fun (off,tmc,_,nm,args) ->
      entry off, C4_SAFE_CALL_TAC mc exec off tmc args allowed nm) callees in
  let fbody = list_mk_comb(mk_var("f_ev_body",
                  itlist (fun v t -> mk_fun_ty (type_of v) t) allowed
                    `:(uarch_event)list`),
                argv @ [`pc:num`;
                        subst [mk_small_numeral frame,`n:num`]
                          `word_sub stackpointer (word n):int64`;
                        `returnaddress:int64`]) in
  MAP_EVERY (fun (_,_,th,nm,_) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm)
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
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  CB_SAFE_RUN_TAC exec calls `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The statement of a routine's safety from its correctness goal: only the
   pointer arguments argv, pc, stackpointer and returnaddress quantified, the
   nonoverlapping antecedents kept, the value facts of the precondition
   dropped and the events added, the readable and writable regions rd, wr. *)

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

let c4_frame_regions d rds wrs =
  let sub = subst [mk_small_numeral d,`d:num`; mk_small_numeral (d + 8),`d8:num`] in
  mk_list(rds @ [sub `(word_sub stackpointer (word d),d8):int64#num`],
          `:int64#num`),
  mk_list(wrs @ [sub `(word_sub stackpointer (word d),d):int64#num`],
          `:int64#num`);;

let P384_JSCALARMULBASE_LAST_SAFE = time prove
 (let rd,wr = c4_frame_regions c4_last_depth
    [`(st,240):int64#num`; `(out,144):int64#num`] [`(out,144):int64#num`] in
  c4_safe_of_goal p384_jscalarmulbase_last_goal [`out:int64`; `st:int64`]
    rd wr,
  C4_SAFE_ROUTINE_TAC [`out:int64`; `st:int64`] c4_last_depth
    c4_safe_callees);;

let P384_JSCALARMULBASE_BEGIN_SAFE = time prove
 (let rd,wr = c4_frame_regions c4_begin_depth
    [`(st,240):int64#num`; `(ep,3552):int64#num`; `(h2p,48):int64#num`]
    [`(st,240):int64#num`] in
  c4_safe_of_goal p384_jscalarmulbase_begin_goal
    [`st:int64`; `ep:int64`; `h2p:int64`] rd wr,
  C4_SAFE_ROUTINE_TAC [`st:int64`; `ep:int64`; `h2p:int64`] c4_begin_depth
    c4_safe_callees);;

let P384_JSCALARMULBASE_COLUMN_SAFE = time prove
 (let rd,wr = c4_frame_regions c4_column_depth
    [`(st,240):int64#num`; `(ep,3552):int64#num`; `(h2p,48):int64#num`]
    [`(st,240):int64#num`] in
  c4_safe_of_goal p384_jscalarmulbase_column_goal
    [`st:int64`; `ep:int64`; `h2p:int64`] rd wr,
  C4_SAFE_ROUTINE_TAC [`st:int64`; `ep:int64`; `h2p:int64`] c4_column_depth
    c4_safe_callees);;

(* The byte transposition: no calls; the SIMD values are simplified after
   each step (C4_SIMD_STEPS_TAC) as in its correctness proof. *)

let C4_SAFE_RUN_SIMD_TAC exec stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = cb_state_num (asl,w) in
    (C4_SIMD_STEPS_TAC exec [n+1] THEN loop) (asl,w) in
  loop;;

let P384_JSCALARMULBASE_TRANSPOSE_SAFE = time prove
 (let rd,wr = c4_frame_regions 392
    [`(src,512):int64#num`; `(shp,32):int64#num`; `(dst,1120):int64#num`]
    [`(dst,1120):int64#num`] in
  c4_safe_of_goal p384_jscalarmulbase_transpose_goal
    [`src:int64`; `dst:int64`; `shp:int64`] rd wr,
  let exec = P384_JSCALARMULBASE_ROUTINES_EXEC in
  CONCRETIZE_F_EVENTS_TAC
   `\(src:int64) (dst:int64) (shp:int64) (pc:num) (stackpointer:int64)
     (returnaddress:int64).
      f_ev_body src dst shp pc (word_sub stackpointer (word 392))
        returnaddress :(uarch_event)list` THEN
  META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `src:int64`; `dst:int64`; `shp:int64`;
    `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 392 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  C4_SAFE_RUN_SIMD_TAC exec `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The routines with loops: the event traces by ENUMERATEL over the loop
   (ENSURES_EVENTS_WHILE_UP2_TAC), the loop invariants keeping only the
   addresses, the counters and the saved return address and registers. *)

let C4_LOOP_COND_TAC k =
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

let C4_SAFE_COUNTER_TAC k =
  UNDISCH_TAC (mk_binop `(<):num->num->bool` `i:num` (mk_small_numeral k)) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let C4_SAFE_BODY_FINISH_TAC k =
  REPEAT CONJ_TAC THEN
  FIRST [COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE;
         C4_SAFE_COUNTER_TAC k THEN NO_TAC;
         DISCHARGE_SAFETY_PROPERTY_TAC];;

let C4_TR_SAFE_CALL_TAC allowed n =
  REMOVE_THEN "H_TR_SAFE" (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p384_jscalarmulbase_routines_mc,P384_JSCALARMULBASE_ROUTINES_EXEC,0,
       p384_jscalarmulbase_routines_mc,safety_th)
      [`e:(uarch_event)list`; `read RSI s`; `read RDI s`; `read RDX s`;
       `pc:num`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] n
    THENL [EXISTS_E2_TAC(ref allowed); LABEL_TAC "H_TR_SAFE" safety_th]);;

let c4_loop_f_events argv frame k =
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
                        mk_small_numeral k),
                mk_abs(`i:num`,mk_comb(list_mk_comb(fbody,args),`i:num`)))),
        list_mk_comb(fpre,args))));;

let c4_lookup_safe_inv = `\i s.
  read RSP s = word_add stackpointer (word 400) /\
  read (memory :> bytes64 (word_add stackpointer (word 1944))) s =
  returnaddress /\
  read RSI s = word_add xp (word(128 * i)) /\
  read RDX s = word_add stackpointer (word(400 + 32 * i)) /\
  read RCX s = word(48 - i) /\
  read RDI s = out /\ read R8 s = kp`;;

let P384_JSCALARMULBASE_LOOKUP_SAFE = time prove
 (let rd,wr = c4_frame_regions 1944
    [`(out,1152):int64#num`; `(xp,30720):int64#num`; `(ctlp,16):int64#num`;
     `(negp,16):int64#num`; `(kp,192):int64#num`]
    [`(out,1152):int64#num`] in
  c4_safe_of_goal p384_jscalarmulbase_lookup_goal
    [`out:int64`; `xp:int64`; `ctlp:int64`; `negp:int64`; `kp:int64`] rd wr,
  let exec = P384_JSCALARMULBASE_ROUTINES_EXEC in
  let argv = [`out:int64`; `xp:int64`; `ctlp:int64`; `negp:int64`;
              `kp:int64`] in
  let allowed = argv @ [`pc:num`; `stackpointer:int64`;
                        `returnaddress:int64`] in
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMULBASE_TRANSPOSE_SAFE
    "H_TR_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC (c4_loop_f_events argv 1944 48) THEN
  REPEAT META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC
   ([`e:(uarch_event)list`] @ argv @ [`pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC 1944 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `48`
   (mk_binop `(+):num->num->num` `pc:num`
      (mk_small_numeral(c4_rel_lookup + 0x62)))
   (mk_binop `(+):num->num->num` `pc:num`
      (mk_small_numeral(c4_rel_lookup + 0x101)))
   c4_lookup_safe_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--16) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN X86_STEPS_TAC exec (1--31) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    C4_LOOP_COND_TAC 48 THEN C4_SAFE_BODY_FINISH_TAC 48;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC exec (1--3) THEN C4_TR_SAFE_CALL_TAC allowed 4 THEN
    X86_STEPS_TAC exec (5--7) THEN C4_TR_SAFE_CALL_TAC allowed 8 THEN
    X86_STEPS_TAC exec (9--11) THEN C4_TR_SAFE_CALL_TAC allowed 12 THEN
    X86_STEPS_TAC exec (13--15) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

let c4_digits_safe_inv = `\i s.
  read RSP s = stackpointer /\
  read (memory :> bytes64 (word_add stackpointer (word 16))) s =
  returnaddress /\
  read (memory :> bytes64 (word_add stackpointer (word 8))) s = init_RBX /\
  read (memory :> bytes64 stackpointer) s = init_RBP /\
  read RDI s = out /\ read RSI s = word i`;;

let P384_JSCALARMULBASE_DIGITS_SAFE = time prove
 (let rd,wr = c4_frame_regions 16
    [`(kb,48):int64#num`; `(out,128):int64#num`]
    [`(out,128):int64#num`] in
  c4_safe_of_goal p384_jscalarmulbase_digits_goal
    [`out:int64`; `kb:int64`] rd wr,
  let exec = P384_JSCALARMULBASE_ROUTINES_EXEC in
  let argv = [`out:int64`; `kb:int64`] in
  let pcoff k = mk_binop `(+):num->num->num` `pc:num`
                 (mk_small_numeral(c4_rel_digits + k)) in
  CONCRETIZE_F_EVENTS_TAC (c4_loop_f_events argv 16 12) THEN
  REPEAT META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC
   ([`e:(uarch_event)list`] @ argv @ [`pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `12` (pcoff 0x40) (pcoff 0x23e)
   c4_digits_safe_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--18) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN X86_STEPS_TAC exec (1--137) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    C4_LOOP_COND_TAC 12 THEN C4_SAFE_BODY_FINISH_TAC 12;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC exec (1--25) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* The main code: no loop, the 18 calls of the routines by their safety
   theorems, the RIP-relative address of the table folded to word tables. *)

let C4_MAIN_SAFE_CALL_TAC allowed args th_name n =
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (SPECL [`pc:num`; `tables:num`] p384_jscalarmulbase_tmc,
       P384_JSCALARMULBASE_EXEC,1037,p384_jscalarmulbase_routines_mc,
       safety_th)
      ([`e:(uarch_event)list`] @ args @
       [`pc + 1037`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`])
      n THENL
     [EXISTS_E2_TAC(ref allowed); LABEL_TAC th_name safety_th]);;

let C4_MAIN_SAFE_RUN_TAC =
  let exec = P384_JSCALARMULBASE_EXEC in
  let rd r = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,
                             r),`s:x86state`) in
  let allowed = [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`;
                 `stackpointer:int64`] in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num`
              (mk_small_numeral(1037 + off))) in
  let calls =
   [entry c4_rel_digits,
      C4_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`] "H_DG_SAFE";
    entry c4_rel_lookup,
      C4_MAIN_SAFE_CALL_TAC allowed
        [rd `RDI`; rd `RSI`; rd `RDX`; rd `RCX`; rd `R8`] "H_LK_SAFE";
    entry c4_rel_begin,
      C4_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`; rd `RDX`] "H_BG_SAFE";
    entry c4_rel_column,
      C4_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`; rd `RDX`] "H_CL_SAFE";
    entry c4_rel_last,
      C4_MAIN_SAFE_CALL_TAC allowed [rd `RDI`; rd `RSI`] "H_LS_SAFE"] in
  let lea = `word(pc + 329):int64` and stop = `word(pc + 1019):int64` in
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = cb_state_num (asl,w) in
    let sn = mk_var("s"^string_of_int(n+1),`:x86state`) in
    let tac =
      if r = lea then
        X86_STEPS_TAC exec [n+1] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
           lhand(concl th) = mk_comb(`read R15`,sn))) THEN
        IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC
      else match List.filter (fun (r',_) -> r' = r) calls with
          (_,t)::_ -> t (n+1)
        | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`49392`]
    ~keep_maychanges:true
    (assoc "p384_jscalarmulbase" subroutine_signatures)
    P384_JSCALARMULBASE_CORRECT
    P384_JSCALARMULBASE_EXEC;;

let P384_JSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           riprel32_within_bounds tables (pc + 336) /\
           ALL (nonoverlapping (stackpointer,7000))
           [word pc,10510; word tables,49392; res,144; scalar,48] /\
           ALL (nonoverlapping (res,144)) [word pc,10510]
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc)
                    (p384_jscalarmulbase_tmc pc tables) /\
                    read RIP s = word (pc + 17) /\
                    bytes_loaded s (word tables)
                    p384_jscalarmulbase_table_data /\
                    read RSP s = word_add stackpointer (word 1952) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 1019) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,48; res,144; stackpointer,7000;
                          word tables,49392]
                         [res,144; stackpointer,7000]))
               (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                MAYCHANGE
                [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                 ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
                MAYCHANGE
                [memory :> bytes (res,144);
                 memory :> bytes (stackpointer,7000)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMULBASE_DIGITS_SAFE "H_DG_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMULBASE_LOOKUP_SAFE "H_LK_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMULBASE_BEGIN_SAFE "H_BG_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMULBASE_COLUMN_SAFE "H_CL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JSCALARMULBASE_LAST_SAFE "H_LS_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC
   `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
      f_ev_main scalar res tables pc stackpointer:(uarch_event)list` THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst P384_JSCALARMULBASE_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P384_JSCALARMULBASE_BYTES_LOADED_DATA] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  C4_MAIN_SAFE_RUN_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The subroutine, first with the precise SIMD frame. *)

let p384_jscalarmulbase_noibt_safe_goal =
 `exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 336) /\
        ALL (nonoverlapping (word_sub stackpointer (word 7048),7048))
        [word pc,LENGTH (p384_jscalarmulbase_tmc pc tables);
         word tables,49392; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_jscalarmulbase_tmc pc tables);
         word_sub stackpointer (word 7048),7056]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_jscalarmulbase_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_jscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 7048))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 7048),7056;
                         word tables,49392]
                        [res,144; word_sub stackpointer (word 7048),7048]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7048),7048)])`;;

let P384_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA = time prove
 (hmb_simd_frame 15 p384_jscalarmulbase_noibt_safe_goal,
  REWRITE_TAC[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_JSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULBASE_EXEC]
    P384_JSCALARMULBASE_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 7048 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_JSCALARMULBASE_NOIBT_SUBROUTINE_SAFE = time prove
 (p384_jscalarmulbase_noibt_safe_goal,
  HMB_FRAME_WEAKEN_SAFE_TAC
   P384_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA);;

let P384_JSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 340) /\
        ALL (nonoverlapping (word_sub stackpointer (word 7048),7048))
        [word pc,LENGTH (p384_jscalarmulbase_mc pc tables);
         word tables,49392; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_jscalarmulbase_mc pc tables);
         word_sub stackpointer (word 7048),7056]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_jscalarmulbase_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_jscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 7048))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 7048),7056;
                         word tables,49392]
                        [res,144; word_sub stackpointer (word 7048),7048]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7048),7048)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_NOIBT_SUBROUTINE_SAFE)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 492) /\
        ALL (nonoverlapping (word_sub stackpointer (word 7240),7240))
        [word pc,LENGTH (p384_jscalarmulbase_windows_tmc pc tables);
         word tables,49392; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_jscalarmulbase_windows_tmc pc tables);
         word_sub stackpointer (word 7240),7248]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_jscalarmulbase_windows_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_jscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 7240))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 7240),7248;
                         word tables,49392]
                        [res,144; word_sub stackpointer (word 7240),7240]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7240),7240)])`,
  HMB_WINDOWS_SAFE_TAC
   (p384_jscalarmulbase_windows_tmc,
    WINDOWS_P384_JSCALARMULBASE_EXEC)
   (p384_jscalarmulbase_tmc,P384_JSCALARMULBASE_EXEC,
    P384_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA)
   P384_JSCALARMULBASE_BYTES_LOADED_DATA 7240 (15,0x9c,17,31));;

let P384_JSCALARMULBASE_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 496) /\
        ALL (nonoverlapping (word_sub stackpointer (word 7240),7240))
        [word pc,LENGTH (p384_jscalarmulbase_windows_mc pc tables);
         word tables,49392; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_jscalarmulbase_windows_mc pc tables);
         word_sub stackpointer (word 7240),7248]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_jscalarmulbase_windows_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_jscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 7240))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 7240),7248;
                         word tables,49392]
                        [res,144; word_sub stackpointer (word 7240),7240]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 7240),7240)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE)));;
