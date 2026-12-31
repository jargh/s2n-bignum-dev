(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Double scalar multiplication for NIST P-256, not constant-time: given a   *)
(* point P and scalars n and m, compute n * P + m * G for the standard       *)
(* generator G, all coordinates in the Montgomery domain. One doubling chain *)
(* over the 257 wNAF positions in the tangent coordinates of                 *)
(* p256_montjscalarmul (through a byte-identical copy of its local routines, *)
(* whose theorems are used), with width-7 digits of n and the table of odd   *)
(* multiples of P at a common scale F computed by the table routine of       *)
(* p256_montjscalarmul, and width-10 digits of m with a static table of the  *)
(* 256 odd multiples G, 3 * G, ..., 511 * G in affine coordinates, each      *)
(* entry rescaled to F by two multiplications. The cases outside the chain   *)
(* (P at infinity, both scalars zero, an addition with result z = 0) are     *)
(* handed to a copy of the previous version of this function, by a tail     *)
(* jump with the original arguments; it uses the first 64 table entries.     *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp256.ml";;
needs "Library/isum.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "x86/proofs/p256_montjdouble.ml";;
needs "x86/proofs/bignum_montinv_p256.ml";;
needs "x86/proofs/bignum_montmul_p256.ml";;
needs "x86/proofs/bignum_montsqr_p256.ml";;
needs "x86/proofs/consttime.ml";;
needs "common/p256_scalarmuldouble.ml";;
needs "x86/proofs/utils/p256_scalarmuldouble_common.ml";;
needs "x86/proofs/p256_montjscalarmul.ml";;
needs "x86/proofs/utils/p256_jscalarmuldouble_chain.ml";;

(* ------------------------------------------------------------------------- *)
(* Code. The standard and Windows versions share the code after the entry    *)
(* (the Windows entry calls the standard ABI code): the main code and its    *)
(* local recoding routine, a copy of the local routines of                   *)
(* p256_montjscalarmul, padding, and a copy of the previous version of       *)
(* this function, whose table address is this function's table. Offsets      *)
(* are those of the trimmed code.                                            *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmuldouble_VARIABLE_TIME_main_body :
  'a. int list -> (int list -> 'a) -> (string * int -> 'a) -> 'a list =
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
  0x48; 0x89; 0x74; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rsi) *)
  0x48; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rdx) *)
  0x48; 0x89; 0x4c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rcx) *)
  0x4c; 0x8d; 0x3d]); ADDR ("p256_montjscalarmuldouble_VARIABLE_TIME_rodata_data",(-4)); b[
                           (* LEA (% r15) (Riprel (word_sx (iword (&WHOLE_READONLY_data - (&pc + &47))))) *)
  0x48; 0x8b; 0x42; 0x40;  (* MOV (% rax) (Memop Quadword (%% (rdx,64))) *)
  0x48; 0x0b; 0x42; 0x48;  (* OR (% rax) (Memop Quadword (%% (rdx,72))) *)
  0x48; 0x0b; 0x42; 0x50;  (* OR (% rax) (Memop Quadword (%% (rdx,80))) *)
  0x48; 0x0b; 0x42; 0x58;  (* OR (% rax) (Memop Quadword (%% (rdx,88))) *)
  0x0f; 0x84; 0x74; 0x03; 0x00; 0x00;
                           (* JE (Imm32 (word 884)) *)
  0x48; 0x89; 0xe7;        (* MOV (% rdi) (% rsp) *)
  0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
  0x49; 0x8d; 0x97; 0x00; 0x40; 0x00; 0x00;
                           (* LEA (% rdx) (%% (r15,16384)) *)
  0xe8; 0xa9; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1193)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,128)) *)
  0xe8; 0xd7; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8151)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3520)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0xe8; 0x3d; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7485)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,3520)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,3520)) *)
  0xe8; 0xe3; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8675)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x40;
                           (* LEA (% rsi) (%% (rsp,64)) *)
  0xe8; 0xd4; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8916)) *)
  0x48; 0x8b; 0x74; 0x24; 0x08;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x89; 0x84; 0x24; 0x50; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3408))) (% rax) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x84; 0x24; 0x58; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3416))) (% rax) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x84; 0x24; 0x60; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3424))) (% rax) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x89; 0x84; 0x24; 0x68; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3432))) (% rax) *)
  0x48; 0x8b; 0x01;        (* MOV (% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x89; 0x84; 0x24; 0x78; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3448))) (% rax) *)
  0x48; 0x8b; 0x41; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3456))) (% rax) *)
  0x48; 0x8b; 0x41; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3464))) (% rax) *)
  0x48; 0x8b; 0x41; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3472))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x84; 0x24; 0x70; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3440))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x98; 0x0d; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3480))) (% rax) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2368)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,3408)) *)
  0xba; 0x07; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 7)) *)
  0xe8; 0xc0; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 704)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x48; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x78; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,3448)) *)
  0xba; 0x0a; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 10)) *)
  0xe8; 0xa6; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 678)) *)
  0x41; 0xbc; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% r12d) (Imm32 (word 256)) *)
  0x42; 0x0f; 0xb7; 0x84; 0x64; 0x40; 0x09; 0x00; 0x00;
                           (* MOVZX (% eax) (Memop Word (%%%% (rsp,1,r12,&2368))) *)
  0x42; 0x0f; 0xb7; 0x8c; 0x64; 0x48; 0x0b; 0x00; 0x00;
                           (* MOVZX (% ecx) (Memop Word (%%%% (rsp,1,r12,&2888))) *)
  0x09; 0xc8;              (* OR (% eax) (% ecx) *)
  0x75; 0x0b;              (* JNE (Imm8 (word 11)) *)
  0x49; 0x83; 0xec; 0x01;  (* SUB (% r12) (Imm8 (word 1)) *)
  0x73; 0xe4;              (* JAE (Imm8 (word 228)) *)
  0xe9; 0x38; 0x02; 0x00; 0x00;
                           (* JMP (Imm32 (word 568)) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x46; 0x0f; 0xbf; 0xb4; 0x64; 0x40; 0x09; 0x00; 0x00;
                           (* MOVSX (% r14d) (Memop Word (%%%% (rsp,1,r12,&2368))) *)
  0x45; 0x85; 0xf6;        (* TEST (% r14d) (% r14d) *)
  0x74; 0x29;              (* JE (Imm8 (word 41)) *)
  0x41; 0x8d; 0x46; 0xff;  (* LEA (% eax) (%% (r14,18446744073709551615)) *)
  0xc1; 0xe0; 0x05;        (* SHL (% eax) (Imm8 (word 5)) *)
  0x48; 0x8d; 0xb4; 0x04; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%%%% (rsp,0,rax,&320)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0xe8; 0x8a; 0x16; 0x00; 0x00;
                           (* CALL (Imm32 (word 5770)) *)
  0xe9; 0x24; 0x01; 0x00; 0x00;
                           (* JMP (Imm32 (word 292)) *)
  0x46; 0x0f; 0xbf; 0xb4; 0x64; 0x48; 0x0b; 0x00; 0x00;
                           (* MOVSX (% r14d) (Memop Word (%%%% (rsp,1,r12,&2888))) *)
  0x41; 0x8d; 0x46; 0xff;  (* LEA (% eax) (%% (r14,18446744073709551615)) *)
  0xc1; 0xe0; 0x05;        (* SHL (% eax) (Imm8 (word 5)) *)
  0x49; 0x8d; 0x1c; 0x07;  (* LEA (% rbx) (%%% (r15,0,rax)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3520)) *)
  0x48; 0x89; 0xde;        (* MOV (% rsi) (% rbx) *)
  0x48; 0x8d; 0x54; 0x24; 0x20;
                           (* LEA (% rdx) (%% (rsp,32)) *)
  0xe8; 0xdc; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7132)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3552)) *)
  0x48; 0x8d; 0x73; 0x20;  (* LEA (% rsi) (%% (rbx,32)) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0xe8; 0xc6; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 7110)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,3520)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0xe8; 0x29; 0x16; 0x00; 0x00;
                           (* CALL (Imm32 (word 5673)) *)
  0x49; 0x83; 0xec; 0x01;  (* SUB (% r12) (Imm8 (word 1)) *)
  0x0f; 0x82; 0x6a; 0x01; 0x00; 0x00;
                           (* JB (Imm32 (word 362)) *)
  0x42; 0x0f; 0xb7; 0x84; 0x64; 0x40; 0x09; 0x00; 0x00;
                           (* MOVZX (% eax) (Memop Word (%%%% (rsp,1,r12,&2368))) *)
  0x42; 0x0f; 0xb7; 0x8c; 0x64; 0x48; 0x0b; 0x00; 0x00;
                           (* MOVZX (% ecx) (Memop Word (%%%% (rsp,1,r12,&2888))) *)
  0x09; 0xc8;              (* OR (% eax) (% ecx) *)
  0x75; 0x13;              (* JNE (Imm8 (word 19)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0xe8; 0xfc; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6140)) *)
  0x41; 0x83; 0xf5; 0x01;  (* XOR (% r13d) (Imm8 (word 1)) *)
  0xeb; 0xcd;              (* JMP (Imm8 (word 205)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0xe8; 0xa9; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6313)) *)
  0x41; 0x83; 0xf5; 0x01;  (* XOR (% r13d) (Imm8 (word 1)) *)
  0x46; 0x0f; 0xbf; 0xb4; 0x64; 0x40; 0x09; 0x00; 0x00;
                           (* MOVSX (% r14d) (Memop Word (%%%% (rsp,1,r12,&2368))) *)
  0x45; 0x85; 0xf6;        (* TEST (% r14d) (% r14d) *)
  0x74; 0x76;              (* JE (Imm8 (word 118)) *)
  0x44; 0x89; 0xf0;        (* MOV (% eax) (% r14d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x41; 0x0f; 0x48; 0xc6;  (* CMOVS (% eax) (% r14d) *)
  0x83; 0xe8; 0x01;        (* SUB (% eax) (Imm8 (word 1)) *)
  0xc1; 0xe0; 0x05;        (* SHL (% eax) (Imm8 (word 5)) *)
  0x48; 0x8d; 0x9c; 0x04; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rbx) (%%%% (rsp,0,rax,&320)) *)
  0x44; 0x89; 0xf6;        (* MOV (% esi) (% r14d) *)
  0xc1; 0xee; 0x1f;        (* SHR (% esi) (Imm8 (word 31)) *)
  0x44; 0x31; 0xee;        (* XOR (% esi) (% r13d) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3552)) *)
  0x48; 0x8d; 0x53; 0x20;  (* LEA (% rdx) (%% (rbx,32)) *)
  0xe8; 0xa3; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8867)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x89; 0xde;        (* MOV (% rsi) (% rbx) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,3552)) *)
  0xe8; 0xcb; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6347)) *)
  0x41; 0x83; 0xf5; 0x01;  (* XOR (% r13d) (Imm8 (word 1)) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x0b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x0b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x0b; 0x84; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,248))) *)
  0x0f; 0x84; 0xda; 0x00; 0x00; 0x00;
                           (* JE (Imm32 (word 218)) *)
  0x46; 0x0f; 0xbf; 0xb4; 0x64; 0x48; 0x0b; 0x00; 0x00;
                           (* MOVSX (% r14d) (Memop Word (%%%% (rsp,1,r12,&2888))) *)
  0x45; 0x85; 0xf6;        (* TEST (% r14d) (% r14d) *)
  0x0f; 0x84; 0x26; 0xff; 0xff; 0xff;
                           (* JE (Imm32 (word 4294967078)) *)
  0x44; 0x89; 0xf0;        (* MOV (% eax) (% r14d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x41; 0x0f; 0x48; 0xc6;  (* CMOVS (% eax) (% r14d) *)
  0x83; 0xe8; 0x01;        (* SUB (% eax) (Imm8 (word 1)) *)
  0xc1; 0xe0; 0x05;        (* SHL (% eax) (Imm8 (word 5)) *)
  0x49; 0x8d; 0x1c; 0x07;  (* LEA (% rbx) (%%% (r15,0,rax)) *)
  0x44; 0x89; 0xf5;        (* MOV (% ebp) (% r14d) *)
  0xc1; 0xed; 0x1f;        (* SHR (% ebp) (Imm8 (word 31)) *)
  0x44; 0x31; 0xed;        (* XOR (% ebp) (% r13d) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3520)) *)
  0x48; 0x89; 0xde;        (* MOV (% rsi) (% rbx) *)
  0x48; 0x8d; 0x54; 0x24; 0x20;
                           (* LEA (% rdx) (%% (rsp,32)) *)
  0xe8; 0x9e; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6814)) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0x48; 0x8d; 0x44; 0x24; 0x60;
                           (* LEA (% rax) (%% (rsp,96)) *)
  0x85; 0xed;              (* TEST (% ebp) (% ebp) *)
  0x48; 0x0f; 0x45; 0xd0;  (* CMOVNE (% rdx) (% rax) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3552)) *)
  0x48; 0x8d; 0x73; 0x20;  (* LEA (% rsi) (%% (rbx,32)) *)
  0xe8; 0x7d; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6781)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x0d; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,3520)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0d; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,3552)) *)
  0xe8; 0x20; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6176)) *)
  0x41; 0x83; 0xf5; 0x01;  (* XOR (% r13d) (Imm8 (word 1)) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x0b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x0b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x0b; 0x84; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,248))) *)
  0x74; 0x33;              (* JE (Imm8 (word 51)) *)
  0xe9; 0x8c; 0xfe; 0xff; 0xff;
                           (* JMP (Imm32 (word 4294966924)) *)
  0x48; 0x8b; 0x3c; 0x24;  (* MOV (% rdi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0xe8; 0x99; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6553)) *)
  0x48; 0x81; 0xc4; 0x48; 0x11; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 4424)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xc3;                    (* RET *)
  0x48; 0x8b; 0x3c; 0x24;  (* MOV (% rdi) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x74; 0x24; 0x08;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x8b; 0x54; 0x24; 0x10;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x81; 0xc4; 0x48; 0x11; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 4424)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xe9; 0x22; 0x34; 0x00; 0x00;
                           (* JMP (Imm32 (word 13346)) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%%% (rax,0,rax))) *)
  0x49; 0x89; 0xd0;        (* MOV (% r8) (% rdx) *)
  0x89; 0xd1;              (* MOV (% ecx) (% edx) *)
  0x41; 0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r9d) (Imm32 (word 1)) *)
  0x49; 0xd3; 0xe1;        (* SHL (% r9) (% cl) *)
  0xff; 0xc9;              (* DEC (% ecx) *)
  0x41; 0xba; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r10d) (Imm32 (word 1)) *)
  0x49; 0xd3; 0xe2;        (* SHL (% r10) (% cl) *)
  0x49; 0xff; 0xc9;        (* DEC (% r9) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x21; 0xc8;        (* AND (% rax) (% r9) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x4c; 0x21; 0xd1;        (* AND (% rcx) (% r10) *)
  0x48; 0x8d; 0x14; 0x09;  (* LEA (% rdx) (%%% (rcx,0,rcx)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x48; 0x01; 0xc2;        (* ADD (% rdx) (% rax) *)
  0x48; 0xd1; 0xe8;        (* SHR (% rax) (Imm8 (word 1)) *)
  0x48; 0x0f; 0x42; 0xc1;  (* CMOVB (% rax) (% rcx) *)
  0x49; 0x0f; 0x43; 0xd1;  (* CMOVAE (% rdx) (% r9) *)
  0x66; 0x42; 0x89; 0x14; 0x5f;
                           (* MOV (Memop Word (%%% (rdi,1,r11))) (% dx) *)
  0x4b; 0x8d; 0x0c; 0x03;  (* LEA (% rcx) (%%% (r11,0,r8)) *)
  0x48; 0x89; 0xca;        (* MOV (% rdx) (% rcx) *)
  0x48; 0xc1; 0xea; 0x06;  (* SHR (% rdx) (Imm8 (word 6)) *)
  0x48; 0x8b; 0x14; 0xd6;  (* MOV (% rdx) (Memop Quadword (%%% (rsi,3,rdx))) *)
  0x48; 0xd3; 0xea;        (* SHR (% rdx) (% cl) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x01; 0xd0;        (* ADD (% rax) (% rdx) *)
  0x49; 0xff; 0xc3;        (* INC (% r11) *)
  0x49; 0x81; 0xfb; 0x01; 0x01; 0x00; 0x00;
                           (* CMP (% r11) (Imm32 (word 257)) *)
  0x75; 0xb6;              (* JNE (Imm8 (word 182)) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x90               (* NOP *)
]];;

(* The padding from the end of the copy of the routines of p256_montjscalarmul
   to the copy of the previous version (at 4 mod 64). *)

let dmul_pad_fb = [
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00;
  0x00; 0x00; 0x00; 0x66; 0x66; 0x2e; 0x0f; 0x1f;
  0x84; 0x00; 0x00; 0x00; 0x00; 0x00; 0x66; 0x66;
  0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00;
  0x00; 0x66; 0x0f; 0x1f; 0x44; 0x00; 0x00; 0x90;
  0x90; 0x90; 0x90
];;

let p256_montjscalarmuldouble_VARIABLE_TIME_fb_body :
  'a. int list -> (int list -> 'a) -> (string * int -> 'a) -> 'a list =
  fun prefix b ADDR -> [b(prefix @ [
  0x41; 0x57;              (* PUSH (% r15) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x81; 0xec; 0x00; 0x0a; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 2560)) *)
  0x49; 0x89; 0xfc;        (* MOV (% r12) (% rdi) *)
  0x48; 0x8d; 0x1d]); ADDR ("p256_montjscalarmuldouble_VARIABLE_TIME_rodata_data",(-4)); b[
                           (* LEA (% rbx) (Riprel (word_sx (iword (&WHOLE_READONLY_data - (&pc + &31))))) *)
  0x48; 0x8b; 0x01;        (* MOV (% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x89; 0x84; 0x24; 0xc8; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,1992))) (% rax) *)
  0x48; 0x8b; 0x41; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x89; 0x84; 0x24; 0xd0; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2000))) (% rax) *)
  0x48; 0x8b; 0x41; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x89; 0x84; 0x24; 0xd8; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2008))) (% rax) *)
  0x48; 0x8b; 0x41; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x89; 0x84; 0x24; 0xe0; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2016))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x84; 0x24; 0xe8; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2024))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,1984))) (% rax) *)
  0x48; 0x8b; 0x42; 0x40;  (* MOV (% rax) (Memop Quadword (%% (rdx,64))) *)
  0x48; 0x0b; 0x42; 0x48;  (* OR (% rax) (Memop Quadword (%% (rdx,72))) *)
  0x48; 0x0b; 0x42; 0x50;  (* OR (% rax) (Memop Quadword (%% (rdx,80))) *)
  0x48; 0x0b; 0x42; 0x58;  (* OR (% rax) (Memop Quadword (%% (rdx,88))) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0xa0; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,1952))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x08;  (* MOV (% r8) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0xa8; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,1960))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0xb0; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,1968))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0xb8; 0x07; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,1976))) (% r8) *)
  0x4c; 0x8b; 0x02;        (* MOV (% r8) (Memop Quadword (%% (rdx,0))) *)
  0x4c; 0x0f; 0x44; 0x03;  (* CMOVE (% r8) (Memop Quadword (%% (rbx,0))) *)
  0x4c; 0x89; 0x84; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x08;  (* MOV (% r8) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x08;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,8))) *)
  0x4c; 0x89; 0x84; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x10;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,16))) *)
  0x4c; 0x89; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x18;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,24))) *)
  0x4c; 0x89; 0x84; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x20;  (* MOV (% r8) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x20;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,32))) *)
  0x4c; 0x89; 0x84; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,352))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x28;  (* MOV (% r8) (Memop Quadword (%% (rdx,40))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x28;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,40))) *)
  0x4c; 0x89; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,360))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x30;  (* MOV (% r8) (Memop Quadword (%% (rdx,48))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x30;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,48))) *)
  0x4c; 0x89; 0x84; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,368))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x38;  (* MOV (% r8) (Memop Quadword (%% (rdx,56))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x38;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,56))) *)
  0x4c; 0x89; 0x84; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,376))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x40;  (* MOV (% r8) (Memop Quadword (%% (rdx,64))) *)
  0x49; 0xc7; 0xc1; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Imm32 (word 1)) *)
  0x4d; 0x0f; 0x44; 0xc1;  (* CMOVE (% r8) (% r9) *)
  0x4c; 0x89; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x48;  (* MOV (% r8) (Memop Quadword (%% (rdx,72))) *)
  0x49; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584320)) *)
  0x4d; 0x0f; 0x44; 0xc1;  (* CMOVE (% r8) (% r9) *)
  0x4c; 0x89; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,392))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x50;  (* MOV (% r8) (Memop Quadword (%% (rdx,80))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm32 (word 4294967295)) *)
  0x4d; 0x0f; 0x44; 0xc1;  (* CMOVE (% r8) (% r9) *)
  0x4c; 0x89; 0x84; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,400))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x58;  (* MOV (% r8) (Memop Quadword (%% (rdx,88))) *)
  0x49; 0xb9; 0xfe; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Imm64 (word 4294967294)) *)
  0x4d; 0x0f; 0x44; 0xc1;  (* CMOVE (% r8) (% r9) *)
  0x4c; 0x89; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,408))) (% r8) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2032)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1952)) *)
  0xba; 0x05; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 5)) *)
  0xe8; 0x27; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2087)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf1; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2289)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc8; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1992)) *)
  0xba; 0x08; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 8)) *)
  0xe8; 0x0d; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2061)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,320)) *)
  0xe8; 0x27; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4391)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,416)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,320)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x71; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2673)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,512)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,416)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x57; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2647)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,608)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,512)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x3d; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2621)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,704)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,608)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x23; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2595)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,800)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,704)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0x09; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2569)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,896)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,800)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xef; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2543)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,992)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,896)) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0xe8; 0xd5; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2517)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1600)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,384)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,480)) *)
  0xe8; 0x32; 0x42; 0x00; 0x00;
                           (* CALL (Imm32 (word 16946)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1632)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1600)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,576)) *)
  0xe8; 0x15; 0x42; 0x00; 0x00;
                           (* CALL (Imm32 (word 16917)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1664)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1632)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,672)) *)
  0xe8; 0xf8; 0x41; 0x00; 0x00;
                           (* CALL (Imm32 (word 16888)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1696)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1664)) *)
  0x48; 0x8d; 0x94; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,768)) *)
  0xe8; 0xdb; 0x41; 0x00; 0x00;
                           (* CALL (Imm32 (word 16859)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1728)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1696)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,864)) *)
  0xe8; 0xbe; 0x41; 0x00; 0x00;
                           (* CALL (Imm32 (word 16830)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1760)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1728)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,960)) *)
  0xe8; 0xa1; 0x41; 0x00; 0x00;
                           (* CALL (Imm32 (word 16801)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x00; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1792)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1760)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1056)) *)
  0xe8; 0x84; 0x41; 0x00; 0x00;
                           (* CALL (Imm32 (word 16772)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1792)) *)
  0xe8; 0x5e; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11102)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1760)) *)
  0xe8; 0x52; 0x41; 0x00; 0x00;
                           (* CALL (Imm32 (word 16722)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1056)) *)
  0xe8; 0x35; 0x41; 0x00; 0x00;
                           (* CALL (Imm32 (word 16693)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x18; 0x41; 0x00; 0x00;
                           (* CALL (Imm32 (word 16664)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0xfb; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16635)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x00; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1536)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,992)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1888)) *)
  0xe8; 0xde; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16606)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1568)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1024)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1920)) *)
  0xe8; 0xc1; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16577)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1728)) *)
  0xe8; 0xa4; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16548)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,960)) *)
  0xe8; 0x87; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16519)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x6a; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16490)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x4d; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16461)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1472)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,896)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1888)) *)
  0xe8; 0x30; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16432)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1504)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,928)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1920)) *)
  0xe8; 0x13; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16403)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1696)) *)
  0xe8; 0xf6; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16374)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,864)) *)
  0xe8; 0xd9; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16345)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0xbc; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16316)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x9f; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16287)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1408)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,800)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1888)) *)
  0xe8; 0x82; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16258)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1440)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,832)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1920)) *)
  0xe8; 0x65; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16229)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1664)) *)
  0xe8; 0x48; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16200)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,768)) *)
  0xe8; 0x2b; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16171)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x0e; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16142)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0xf1; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16113)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1344)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,704)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1888)) *)
  0xe8; 0xd4; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16084)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1376)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1920)) *)
  0xe8; 0xb7; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16055)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1632)) *)
  0xe8; 0x9a; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16026)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,672)) *)
  0xe8; 0x7d; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15997)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x60; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15968)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x43; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15939)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x00; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1280)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,608)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1888)) *)
  0xe8; 0x26; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15910)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1312)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,640)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1920)) *)
  0xe8; 0x09; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15881)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1600)) *)
  0xe8; 0xec; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15852)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,576)) *)
  0xe8; 0xcf; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15823)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0xb2; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15794)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x95; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15765)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1216)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,512)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1888)) *)
  0xe8; 0x78; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15736)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1248)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,544)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1920)) *)
  0xe8; 0x5b; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15707)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,384)) *)
  0xe8; 0x3e; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15678)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,480)) *)
  0xe8; 0x21; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15649)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1856)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0x04; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15620)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1856)) *)
  0xe8; 0xe7; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15591)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1152)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,416)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1888)) *)
  0xe8; 0xca; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15562)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1184)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,448)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1920)) *)
  0xe8; 0xad; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15533)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1824)) *)
  0xe8; 0x90; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15504)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1888)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1824)) *)
  0xe8; 0x73; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15475)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1088)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,320)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1888)) *)
  0xe8; 0x56; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15446)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1120)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,352)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1920)) *)
  0xe8; 0x39; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15417)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rax) *)
  0x4c; 0x8d; 0xac; 0x24; 0xf0; 0x07; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,2032)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0xf1; 0x08; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,2289)) *)
  0xbd; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 256)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xfc; 0x09; 0x00; 0x00;
                           (* CALL (Imm32 (word 2556)) *)
  0x41; 0x0f; 0xb6; 0x74; 0x2d; 0x00;
                           (* MOVZX (% esi) (Memop Byte (%%% (r13,0,rbp))) *)
  0x85; 0xf6;              (* TEST (% esi) (% esi) *)
  0x74; 0x1a;              (* JE (Imm8 (word 26)) *)
  0x81; 0xf6; 0x80; 0x00; 0x00; 0x00;
                           (* XOR (% esi) (Imm32 (word 128)) *)
  0x48; 0x81; 0xee; 0x80; 0x00; 0x00; 0x00;
                           (* SUB (% rsi) (Imm32 (word 128)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1088)) *)
  0xe8; 0x1e; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 286)) *)
  0x41; 0x0f; 0xb6; 0x34; 0x2e;
                           (* MOVZX (% esi) (Memop Byte (%%% (r14,0,rbp))) *)
  0x85; 0xf6;              (* TEST (% esi) (% esi) *)
  0x74; 0x15;              (* JE (Imm8 (word 21)) *)
  0x81; 0xf6; 0x80; 0x00; 0x00; 0x00;
                           (* XOR (% esi) (Imm32 (word 128)) *)
  0x48; 0x81; 0xee; 0x80; 0x00; 0x00; 0x00;
                           (* SUB (% rsi) (Imm32 (word 128)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x00; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 256)) *)
  0x48; 0x83; 0xed; 0x01;  (* SUB (% rbp) (Imm8 (word 1)) *)
  0x73; 0xab;              (* JAE (Imm8 (word 171)) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x49; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (r12,0))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x49; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (r12,8))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (r12,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x49; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (r12,24))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x49; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (r12,32))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x49; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (r12,40))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x49; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (r12,48))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x38;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,56))) *)
  0x49; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (r12,56))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x49; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (r12,64))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x49; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (r12,72))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x49; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (r12,80))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x49; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (r12,88))) (% rax) *)
  0x48; 0x81; 0xc4; 0x00; 0x0a; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 2560)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xc3;                    (* RET *)
  0x49; 0x89; 0xd0;        (* MOV (% r8) (% rdx) *)
  0x89; 0xd1;              (* MOV (% ecx) (% edx) *)
  0x41; 0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r9d) (Imm32 (word 1)) *)
  0x49; 0xd3; 0xe1;        (* SHL (% r9) (% cl) *)
  0xff; 0xc9;              (* DEC (% ecx) *)
  0x41; 0xba; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r10d) (Imm32 (word 1)) *)
  0x49; 0xd3; 0xe2;        (* SHL (% r10) (% cl) *)
  0x49; 0xff; 0xc9;        (* DEC (% r9) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x21; 0xc8;        (* AND (% rax) (% r9) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x4c; 0x21; 0xd1;        (* AND (% rcx) (% r10) *)
  0x48; 0x8d; 0x14; 0x09;  (* LEA (% rdx) (%%% (rcx,0,rcx)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x48; 0x01; 0xc2;        (* ADD (% rdx) (% rax) *)
  0x48; 0xd1; 0xe8;        (* SHR (% rax) (Imm8 (word 1)) *)
  0x48; 0x0f; 0x42; 0xc1;  (* CMOVB (% rax) (% rcx) *)
  0x49; 0x0f; 0x43; 0xd1;  (* CMOVAE (% rdx) (% r9) *)
  0x42; 0x88; 0x14; 0x1f;  (* MOV (Memop Byte (%%% (rdi,0,r11))) (% dl) *)
  0x4b; 0x8d; 0x0c; 0x03;  (* LEA (% rcx) (%%% (r11,0,r8)) *)
  0x48; 0x89; 0xca;        (* MOV (% rdx) (% rcx) *)
  0x48; 0xc1; 0xea; 0x06;  (* SHR (% rdx) (Imm8 (word 6)) *)
  0x48; 0x8b; 0x14; 0xd6;  (* MOV (% rdx) (Memop Quadword (%%% (rsi,3,rdx))) *)
  0x48; 0xd3; 0xea;        (* SHR (% rdx) (% cl) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x01; 0xd0;        (* ADD (% rax) (% rdx) *)
  0x49; 0xff; 0xc3;        (* INC (% r11) *)
  0x49; 0x81; 0xfb; 0x01; 0x01; 0x00; 0x00;
                           (* CMP (% r11) (Imm32 (word 257)) *)
  0x75; 0xb7;              (* JNE (Imm8 (word 183)) *)
  0xc3;                    (* RET *)
  0x48; 0x89; 0xf0;        (* MOV (% rax) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x0f; 0x48; 0xc6;  (* CMOVS (% rax) (% rsi) *)
  0x48; 0xd1; 0xe8;        (* SHR (% rax) (Imm8 (word 1)) *)
  0x48; 0xc1; 0xe0; 0x06;  (* SHL (% rax) (Imm8 (word 6)) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x8b; 0x07;        (* MOV (% rax) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x89; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rax) *)
  0x48; 0x8b; 0x47; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rdi,8))) *)
  0x48; 0x89; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rax) *)
  0x48; 0x8b; 0x47; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rdi,16))) *)
  0x48; 0x89; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rax) *)
  0x48; 0x8b; 0x47; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rdi,24))) *)
  0x48; 0x89; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% rax) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x48; 0x2b; 0x47; 0x20;  (* SUB (% rax) (Memop Quadword (%% (rdi,32))) *)
  0x48; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm64 (word 4294967295)) *)
  0x48; 0x1b; 0x4f; 0x28;  (* SBB (% rcx) (Memop Quadword (%% (rdi,40))) *)
  0x48; 0xc7; 0xc2; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 0)) *)
  0x48; 0x1b; 0x57; 0x30;  (* SBB (% rdx) (Memop Quadword (%% (rdi,48))) *)
  0x49; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x1b; 0x47; 0x38;  (* SBB (% r8) (Memop Quadword (%% (rdi,56))) *)
  0x48; 0x85; 0xf6;        (* TEST (% rsi) (% rsi) *)
  0x48; 0x0f; 0x49; 0x47; 0x20;
                           (* CMOVNS (% rax) (Memop Quadword (%% (rdi,32))) *)
  0x48; 0x0f; 0x49; 0x4f; 0x28;
                           (* CMOVNS (% rcx) (Memop Quadword (%% (rdi,40))) *)
  0x48; 0x0f; 0x49; 0x57; 0x30;
                           (* CMOVNS (% rdx) (Memop Quadword (%% (rdi,48))) *)
  0x4c; 0x0f; 0x49; 0x47; 0x38;
                           (* CMOVNS (% r8) (Memop Quadword (%% (rdi,56))) *)
  0x48; 0x89; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% rax) *)
  0x48; 0x89; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% rdx) *)
  0x4c; 0x89; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% r8) *)
  0x48; 0x8d; 0x7c; 0x24; 0x68;
                           (* LEA (% rdi) (%% (rsp,104)) *)
  0x48; 0x8d; 0x74; 0x24; 0x08;
                           (* LEA (% rsi) (%% (rsp,8)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,200)) *)
  0xe8; 0x48; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7752)) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x0b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x0b; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x0b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x0f; 0x85; 0xa1; 0x00; 0x00; 0x00;
                           (* JNE (Imm32 (word 161)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,264)) *)
  0x48; 0x8d; 0x74; 0x24; 0x48;
                           (* LEA (% rsi) (%% (rsp,72)) *)
  0x48; 0x8d; 0x54; 0x24; 0x48;
                           (* LEA (% rdx) (%% (rsp,72)) *)
  0xe8; 0x98; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14744)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,296)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,264)) *)
  0x48; 0x8d; 0x54; 0x24; 0x48;
                           (* LEA (% rdx) (%% (rsp,72)) *)
  0xe8; 0x7e; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14718)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,264)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,232)) *)
  0x48; 0x8d; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,296)) *)
  0xe8; 0x61; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14689)) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x33; 0x44; 0x24; 0x28;
                           (* XOR (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x33; 0x4c; 0x24; 0x30;
                           (* XOR (% rcx) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8b; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x33; 0x54; 0x24; 0x38;
                           (* XOR (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,288))) *)
  0x4c; 0x33; 0x44; 0x24; 0x40;
                           (* XOR (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x4c; 0x09; 0xc2;        (* OR (% rdx) (% r8) *)
  0x48; 0x09; 0xd0;        (* OR (% rax) (% rdx) *)
  0x75; 0x14;              (* JNE (Imm8 (word 20)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x08;
                           (* LEA (% rdi) (%% (rsp,8)) *)
  0x48; 0x8d; 0x74; 0x24; 0x08;
                           (* LEA (% rsi) (%% (rsp,8)) *)
  0xe8; 0x35; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 1845)) *)
  0xe9; 0x93; 0x00; 0x00; 0x00;
                           (* JMP (Imm32 (word 147)) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x48; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xf0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 240)) *)
  0x48; 0x89; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% rdi) *)
  0x48; 0x89; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% rsi) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x40;  (* LEA (% rsi) (%% (rsi,64)) *)
  0xe8; 0x8b; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14987)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0x75; 0x40;  (* LEA (% rsi) (%% (rbp,64)) *)
  0xe8; 0x6a; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14954)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x56; 0x20;  (* LEA (% rdx) (%% (rsi,32)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x75; 0x40;  (* LEA (% rsi) (%% (rbp,64)) *)
  0xe8; 0x03; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14339)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x55; 0x20;  (* LEA (% rdx) (%% (rbp,32)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x76; 0x40;  (* LEA (% rsi) (%% (rsi,64)) *)
  0xe8; 0xe1; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14305)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (rbp,0)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xbf; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14271)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x16;        (* LEA (% rdx) (%% (rsi,0)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0xe8; 0x97; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14231)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x54; 0x24; 0x20;
                           (* LEA (% rdx) (%% (rsp,32)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x74; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14196)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0xe8; 0x47; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14151)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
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
  0x48; 0x2b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x28;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x1b; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% rcx) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x38;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,216))) *)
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
  0xe8; 0x8d; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14477)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0xe8; 0x6f; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14447)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x03; 0x36; 0x00; 0x00;
                           (* CALL (Imm32 (word 13827)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xdf; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13791)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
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
  0xe8; 0xea; 0x34; 0x00; 0x00;
                           (* CALL (Imm32 (word 13546)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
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
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xf8; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13304)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x55; 0x40;  (* LEA (% rdx) (%% (rbp,64)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,160)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,160)) *)
  0xe8; 0xcf; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13263)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0xe8; 0xa5; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13221)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,232))) *)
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
  0x4c; 0x8b; 0x46; 0x40;  (* MOV (% r8) (Memop Quadword (%% (rsi,64))) *)
  0x4c; 0x8b; 0x4e; 0x48;  (* MOV (% r9) (Memop Quadword (%% (rsi,72))) *)
  0x4c; 0x8b; 0x56; 0x50;  (* MOV (% r10) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x8b; 0x5e; 0x58;  (* MOV (% r11) (Memop Quadword (%% (rsi,88))) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x89; 0xca;        (* MOV (% rdx) (% r9) *)
  0x4c; 0x09; 0xd0;        (* OR (% rax) (% r10) *)
  0x4c; 0x09; 0xda;        (* OR (% rdx) (% r11) *)
  0x48; 0x09; 0xd0;        (* OR (% rax) (% rdx) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x4c; 0x8b; 0x65; 0x40;  (* MOV (% r12) (Memop Quadword (%% (rbp,64))) *)
  0x4c; 0x8b; 0x6d; 0x48;  (* MOV (% r13) (Memop Quadword (%% (rbp,72))) *)
  0x4c; 0x8b; 0x75; 0x50;  (* MOV (% r14) (Memop Quadword (%% (rbp,80))) *)
  0x4c; 0x8b; 0x7d; 0x58;  (* MOV (% r15) (Memop Quadword (%% (rbp,88))) *)
  0x4c; 0x89; 0xe3;        (* MOV (% rbx) (% r12) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x4c; 0x09; 0xf3;        (* OR (% rbx) (% r14) *)
  0x4c; 0x09; 0xfa;        (* OR (% rdx) (% r15) *)
  0x48; 0x09; 0xd3;        (* OR (% rbx) (% rdx) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x39; 0xc3;        (* CMP (% rbx) (% rax) *)
  0x4d; 0x0f; 0x42; 0xe0;  (* CMOVB (% r12) (% r8) *)
  0x4d; 0x0f; 0x42; 0xe9;  (* CMOVB (% r13) (% r9) *)
  0x4d; 0x0f; 0x42; 0xf2;  (* CMOVB (% r14) (% r10) *)
  0x4d; 0x0f; 0x42; 0xfb;  (* CMOVB (% r15) (% r11) *)
  0x4c; 0x0f; 0x44; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* CMOVE (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x0f; 0x44; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* CMOVE (% r13) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x0f; 0x44; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* CMOVE (% r14) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x0f; 0x44; 0xbc; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* CMOVE (% r15) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x0f; 0x42; 0x06;  (* CMOVB (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x0f; 0x47; 0x45; 0x00;
                           (* CMOVA (% rax) (Memop Quadword (%% (rbp,0))) *)
  0x48; 0x8b; 0x5c; 0x24; 0x08;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x0f; 0x42; 0x5e; 0x08;
                           (* CMOVB (% rbx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x0f; 0x47; 0x5d; 0x08;
                           (* CMOVA (% rbx) (Memop Quadword (%% (rbp,8))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x10;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x0f; 0x42; 0x4e; 0x10;
                           (* CMOVB (% rcx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x0f; 0x47; 0x4d; 0x10;
                           (* CMOVA (% rcx) (Memop Quadword (%% (rbp,16))) *)
  0x48; 0x8b; 0x54; 0x24; 0x18;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x0f; 0x42; 0x56; 0x18;
                           (* CMOVB (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x0f; 0x47; 0x55; 0x18;
                           (* CMOVA (% rdx) (Memop Quadword (%% (rbp,24))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x0f; 0x42; 0x46; 0x20;
                           (* CMOVB (% r8) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x0f; 0x47; 0x45; 0x20;
                           (* CMOVA (% r8) (Memop Quadword (%% (rbp,32))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x0f; 0x42; 0x4e; 0x28;
                           (* CMOVB (% r9) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x0f; 0x47; 0x4d; 0x28;
                           (* CMOVA (% r9) (Memop Quadword (%% (rbp,40))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x0f; 0x42; 0x56; 0x30;
                           (* CMOVB (% r10) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x0f; 0x47; 0x55; 0x30;
                           (* CMOVA (% r10) (Memop Quadword (%% (rbp,48))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x0f; 0x42; 0x5e; 0x38;
                           (* CMOVB (% r11) (Memop Quadword (%% (rsi,56))) *)
  0x4c; 0x0f; 0x47; 0x5d; 0x38;
                           (* CMOVA (% r11) (Memop Quadword (%% (rbp,56))) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x5f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rcx) *)
  0x48; 0x89; 0x57; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rdx) *)
  0x4c; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r9) *)
  0x4c; 0x89; 0x57; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r11) *)
  0x4c; 0x89; 0x67; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% r13) *)
  0x4c; 0x89; 0x77; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% r15) *)
  0x48; 0x81; 0xc4; 0xf0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 240)) *)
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
  0x48; 0x81; 0xec; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 192)) *)
  0x48; 0x8b; 0x56; 0x40;  (* MOV (% rdx) (Memop Quadword (%% (rsi,64))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0xfa;
                           (* MULX4 (% r15,% r8) (% rdx,% rdx) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x48;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,72))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x66; 0x58;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsi,88))) *)
  0x48; 0x8b; 0x56; 0x50;  (* MOV (% rdx) (Memop Quadword (%% (rsi,80))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x76; 0x58;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsi,88))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x40;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,64))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x48;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,72))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x56; 0x58;  (* MOV (% rdx) (Memop Quadword (%% (rsi,88))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x48;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,72))) *)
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
  0x48; 0x8b; 0x56; 0x48;  (* MOV (% rdx) (Memop Quadword (%% (rsi,72))) *)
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
  0x48; 0x8b; 0x56; 0x50;  (* MOV (% rdx) (Memop Quadword (%% (rsi,80))) *)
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
  0x48; 0x8b; 0x56; 0x58;  (* MOV (% rdx) (Memop Quadword (%% (rsi,88))) *)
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
  0x4c; 0x89; 0x24; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r15) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0xfa;
                           (* MULX4 (% r15,% r8) (% rdx,% rdx) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x28;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x66; 0x38;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x48; 0x8b; 0x56; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rsi,48))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x76; 0x38;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsi,56))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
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
  0x48; 0x8b; 0x56; 0x38;  (* MOV (% rdx) (Memop Quadword (%% (rsi,56))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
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
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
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
  0x48; 0x8b; 0x56; 0x30;  (* MOV (% rdx) (Memop Quadword (%% (rsi,48))) *)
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
  0x48; 0x8b; 0x56; 0x38;  (* MOV (% rdx) (Memop Quadword (%% (rsi,56))) *)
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
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% r15) *)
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
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x54; 0x24; 0x60;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,96))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x4c; 0x24; 0x40;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsp,64))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x54; 0x24; 0x48;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsp,72))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5c; 0x24; 0x50;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsp,80))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x64; 0x24; 0x58;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsp,88))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x4d; 0x11; 0xec;        (* ADC (% r12) (% r13) *)
  0x48; 0x8b; 0x54; 0x24; 0x68;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,104))) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x40;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,64))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x48;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,72))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x50;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,80))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x58;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,88))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x70;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,112))) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x40;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,64))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x48;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,72))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x50;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,80))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% r8) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x58;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,88))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0x49; 0x11; 0xde;        (* ADC (% r14) (% rbx) *)
  0x4d; 0x11; 0xc7;        (* ADC (% r15) (% r8) *)
  0x48; 0x8b; 0x54; 0x24; 0x78;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,120))) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x40;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,64))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x48;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,72))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x50;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,80))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x58;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,88))) *)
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
  0x4c; 0x89; 0x64; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r15) *)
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
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x54; 0x24; 0x20;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,32))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x30;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,48))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x38;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,56))) *)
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
  0x4c; 0x89; 0xa4; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r14) *)
  0x4c; 0x89; 0xbc; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r15) *)
  0x48; 0x8b; 0x54; 0x24; 0x60;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,96))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0xfa;
                           (* MULX4 (% r15,% r8) (% rdx,% rdx) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x54; 0x24; 0x68;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsp,104))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x64; 0x24; 0x78;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsp,120))) *)
  0x48; 0x8b; 0x54; 0x24; 0x70;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,112))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x74; 0x24; 0x78;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsp,120))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x60;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,96))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x68;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,104))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x54; 0x24; 0x78;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,120))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x68;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,104))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x68;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,104))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x70;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,112))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x78;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,120))) *)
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
  0x4c; 0x89; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r13) *)
  0x4c; 0x89; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r14) *)
  0x4c; 0x89; 0xbc; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r15) *)
  0x48; 0x8b; 0x54; 0x24; 0x40;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,64))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0xfa;
                           (* MULX4 (% r15,% r8) (% rdx,% rdx) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x54; 0x24; 0x48;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsp,72))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x64; 0x24; 0x58;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsp,88))) *)
  0x48; 0x8b; 0x54; 0x24; 0x50;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,80))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x74; 0x24; 0x58;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsp,88))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x40;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,64))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x48;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,72))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x54; 0x24; 0x58;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,88))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x48;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,72))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x48;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,72))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x50;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,80))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x58;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,88))) *)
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
  0x4c; 0x89; 0x64; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r15) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x20;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,32))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0xfa;
                           (* MULX4 (% r15,% r8) (% rdx,% rdx) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x54; 0x24; 0x28;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsp,40))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x64; 0x24; 0x38;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsp,56))) *)
  0x48; 0x8b; 0x54; 0x24; 0x30;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,48))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x74; 0x24; 0x38;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsp,56))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x54; 0x24; 0x38;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,40))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x28;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,40))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x30;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,48))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x38;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,56))) *)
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
  0x4c; 0x89; 0x24; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r15) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x54; 0x24; 0x60;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,96))) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x8c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsp,160))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x94; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsp,168))) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsp,176))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0xa4; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsp,184))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x4d; 0x11; 0xec;        (* ADC (% r12) (% r13) *)
  0x48; 0x8b; 0x54; 0x24; 0x68;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,104))) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,160))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,168))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,176))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,184))) *)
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
  0x48; 0x8b; 0x54; 0x24; 0x70;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,112))) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,160))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,168))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,176))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% r8) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,184))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0x49; 0x11; 0xde;        (* ADC (% r14) (% rbx) *)
  0x4d; 0x11; 0xc7;        (* ADC (% r15) (% r8) *)
  0x48; 0x8b; 0x54; 0x24; 0x78;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,120))) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,160))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,168))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,176))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,184))) *)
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
  0x4c; 0x89; 0x64; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r15) *)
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
  0x48; 0x81; 0xc4; 0xc0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 192)) *)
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
  0x48; 0x81; 0xec; 0xd0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 208)) *)
  0x48; 0x89; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rdi) *)
  0x48; 0x89; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rsi) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x40;  (* LEA (% rsi) (%% (rsi,64)) *)
  0xe8; 0x9e; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7582)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8d; 0x55; 0x20;  (* LEA (% rdx) (%% (rbp,32)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x76; 0x40;  (* LEA (% rsi) (%% (rsi,64)) *)
  0xe8; 0x3a; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6970)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8d; 0x55; 0x00;  (* LEA (% rdx) (%% (rbp,0)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x18; 0x1b; 0x00; 0x00;
                           (* CALL (Imm32 (word 6936)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8d; 0x54; 0x24; 0x20;
                           (* LEA (% rdx) (%% (rsp,32)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x20;
                           (* LEA (% rdi) (%% (rsp,32)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xf5; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6901)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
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
  0xe8; 0x5c; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7260)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0xe8; 0x3e; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7230)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8d; 0x16;        (* LEA (% rdx) (%% (rsi,0)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xd7; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6615)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8d; 0x54; 0x24; 0x40;
                           (* LEA (% rdx) (%% (rsp,64)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x40;
                           (* LEA (% rdi) (%% (rsp,64)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xb3; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6579)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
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
  0xe8; 0xbe; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6334)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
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
  0xe8; 0xd0; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6096)) *)
  0x48; 0x8b; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,128)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,128)) *)
  0x48; 0x8d; 0x74; 0x24; 0x20;
                           (* LEA (% rsi) (%% (rsp,32)) *)
  0xe8; 0xa6; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6054)) *)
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
  0x48; 0x8b; 0x46; 0x40;  (* MOV (% rax) (Memop Quadword (%% (rsi,64))) *)
  0x48; 0x8b; 0x56; 0x48;  (* MOV (% rdx) (Memop Quadword (%% (rsi,72))) *)
  0x48; 0x0b; 0x46; 0x50;  (* OR (% rax) (Memop Quadword (%% (rsi,80))) *)
  0x48; 0x0b; 0x56; 0x58;  (* OR (% rdx) (Memop Quadword (%% (rsi,88))) *)
  0x48; 0x09; 0xd0;        (* OR (% rax) (% rdx) *)
  0x4c; 0x8b; 0x04; 0x24;  (* MOV (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x45; 0x00;  (* MOV (% rax) (Memop Quadword (%% (rbp,0))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x08;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x8b; 0x45; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rbp,8))) *)
  0x4c; 0x0f; 0x44; 0xc8;  (* CMOVE (% r9) (% rax) *)
  0x4c; 0x8b; 0x54; 0x24; 0x10;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x8b; 0x45; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rbp,16))) *)
  0x4c; 0x0f; 0x44; 0xd0;  (* CMOVE (% r10) (% rax) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x45; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rbp,24))) *)
  0x4c; 0x0f; 0x44; 0xd8;  (* CMOVE (% r11) (% rax) *)
  0x4c; 0x8b; 0xa4; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x8b; 0x45; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rbp,32))) *)
  0x4c; 0x0f; 0x44; 0xe0;  (* CMOVE (% r12) (% rax) *)
  0x4c; 0x8b; 0xac; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x8b; 0x45; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rbp,40))) *)
  0x4c; 0x0f; 0x44; 0xe8;  (* CMOVE (% r13) (% rax) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0x8b; 0x45; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rbp,48))) *)
  0x4c; 0x0f; 0x44; 0xf0;  (* CMOVE (% r14) (% rax) *)
  0x4c; 0x8b; 0xbc; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r15) (Memop Quadword (%% (rsp,152))) *)
  0x48; 0x8b; 0x45; 0x38;  (* MOV (% rax) (Memop Quadword (%% (rbp,56))) *)
  0x4c; 0x0f; 0x44; 0xf8;  (* CMOVE (% r15) (% rax) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x4c; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r15) *)
  0x4c; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,184))) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x0f; 0x44; 0xc8;  (* CMOVE (% r9) (% rax) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x4c; 0x0f; 0x44; 0xd0;  (* CMOVE (% r10) (% rax) *)
  0xb8; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967294)) *)
  0x4c; 0x0f; 0x44; 0xd8;  (* CMOVE (% r11) (% rax) *)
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
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xf0; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 240)) *)
  0x48; 0x89; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% rdi) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x8d; 0x41; 0xff;  (* LEA (% rax) (%% (rcx,18446744073709551615)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0x48; 0x89; 0x4c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rdx) *)
  0x48; 0x89; 0x4c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rcx) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x8d; 0x41; 0x01;  (* LEA (% rax) (%% (rcx,1)) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0x8d; 0x5a; 0xff;  (* LEA (% rbx) (%% (rdx,18446744073709551615)) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x48; 0xf7; 0xd1;        (* NOT (% rcx) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x48; 0xf7; 0xd2;        (* NOT (% rdx) *)
  0x4c; 0x11; 0xda;        (* ADC (% rdx) (% r11) *)
  0x49; 0x0f; 0x43; 0xc0;  (* CMOVAE (% rax) (% r8) *)
  0x49; 0x0f; 0x43; 0xd9;  (* CMOVAE (% rbx) (% r9) *)
  0x49; 0x0f; 0x43; 0xca;  (* CMOVAE (% rcx) (% r10) *)
  0x49; 0x0f; 0x43; 0xd3;  (* CMOVAE (% rdx) (% r11) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x89; 0x5c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rbx) *)
  0x48; 0x89; 0x4c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rdx) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rax) *)
  0x48; 0xb8; 0x00; 0x00; 0x14; 0x00; 0x00; 0x00; 0x0c; 0x00;
                           (* MOV (% rax) (Imm64 (word 3377699721838592)) *)
  0x48; 0x89; 0x44; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rax) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xe8; 0xff;
                           (* MOV (% rax) (Imm64 (word 18439988674268495872)) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rax) *)
  0x48; 0xb8; 0xff; 0xff; 0xef; 0xff; 0xff; 0xff; 0xfb; 0xff;
                           (* MOV (% rax) (Imm64 (word 18445618173801660415)) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rax) *)
  0x48; 0xb8; 0xff; 0xff; 0xeb; 0xff; 0xff; 0xff; 0x0b; 0x00;
                           (* MOV (% rax) (Imm64 (word 3377699719217151)) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rax) *)
  0x48; 0xc7; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00; 0x0a; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (Imm32 (word 10)) *)
  0x48; 0xc7; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (Imm32 (word 1)) *)
  0xe9; 0x0e; 0x05; 0x00; 0x00;
                           (* JMP (Imm32 (word 1294)) *)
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
  0x48; 0x89; 0xbc; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rdi) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x4c; 0x21; 0xe8;        (* AND (% rax) (% r13) *)
  0x4c; 0x89; 0xf6;        (* MOV (% rsi) (% r14) *)
  0x4c; 0x21; 0xfe;        (* AND (% rsi) (% r15) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x89; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rsi) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xee; 0x3b;
                           (* SHRD (% rsi) (% rbp) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rsi) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x38;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,56))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x38;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xfd; 0x3b;
                           (* SHRD (% rbp) (% rdi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x6c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rbp) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x48; 0x8b; 0x6c; 0x24; 0x20;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x31; 0xcd;        (* XOR (% rbp) (% r9) *)
  0x4c; 0x21; 0xc5;        (* AND (% rbp) (% r8) *)
  0x48; 0xf7; 0xdd;        (* NEG (% rbp) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x48; 0x8b; 0x54; 0x24; 0x48;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x31; 0xda;        (* XOR (% rdx) (% r11) *)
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
  0x48; 0xc1; 0xfd; 0x3b;  (* SAR (% rbp) (Imm8 (word 59)) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rsi) *)
  0x48; 0x8b; 0x74; 0x24; 0x20;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x89; 0x6c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rbp) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x4c; 0x31; 0xee;        (* XOR (% rsi) (% r13) *)
  0x4c; 0x21; 0xe6;        (* AND (% rsi) (% r12) *)
  0x48; 0xf7; 0xde;        (* NEG (% rsi) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x48; 0x8b; 0x54; 0x24; 0x48;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x31; 0xfa;        (* XOR (% rdx) (% r15) *)
  0x4c; 0x21; 0xf2;        (* AND (% rdx) (% r14) *)
  0x48; 0x29; 0xd6;        (* SUB (% rsi) (% rdx) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xdf; 0x3b;
                           (* SHRD (% rdi) (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x7c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdi) *)
  0x48; 0x0f; 0xac; 0xf3; 0x3b;
                           (* SHRD (% rbx) (% rsi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x5c; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rbx) *)
  0x48; 0xc1; 0xfe; 0x3b;  (* SAR (% rsi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rsi) *)
  0x48; 0x8b; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x8b; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,168))) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0x6c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rbp) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x4c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rcx) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x89; 0xb4; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rsi) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x5c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0xac; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rbp) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x4c; 0x21; 0xc3;        (* AND (% rbx) (% r8) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x29; 0xd3;        (* SUB (% rbx) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x89; 0x4c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rdx) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0x4c; 0x21; 0xe1;        (* AND (% rcx) (% r12) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x4c; 0x89; 0xfa;        (* MOV (% rdx) (% r15) *)
  0x4c; 0x21; 0xf2;        (* AND (% rdx) (% r14) *)
  0x48; 0x29; 0xd1;        (* SUB (% rcx) (% rdx) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xca;        (* ADC (% rdx) (% rcx) *)
  0x48; 0x89; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rsi) *)
  0x48; 0x89; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rdx) *)
  0x49; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xe0;
                           (* MOV (% r8) (Imm64 (word 16140901064495857664)) *)
  0x4c; 0x03; 0x44; 0x24; 0x50;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm32 (word 4294967295)) *)
  0x4c; 0x13; 0x4c; 0x24; 0x58;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x49; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r10) (Imm32 (word 536870911)) *)
  0x4c; 0x13; 0x54; 0x24; 0x60;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,96))) *)
  0x49; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x20;
                           (* MOV (% r11) (Imm64 (word 2305843009213693952)) *)
  0x4c; 0x13; 0x5c; 0x24; 0x68;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,104))) *)
  0x49; 0xbc; 0x00; 0x00; 0x00; 0xe0; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r12) (Imm64 (word 2305843008676823040)) *)
  0x4c; 0x13; 0x64; 0x24; 0x70;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0xc1; 0xe8; 0x20;  (* SHR (% r8) (Imm8 (word 32)) *)
  0x49; 0x01; 0xd9;        (* ADD (% r9) (% rbx) *)
  0x4d; 0x11; 0xc2;        (* ADC (% r10) (% r8) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0x48; 0x21; 0xc2;        (* AND (% rdx) (% rax) *)
  0x49; 0x29; 0xc1;        (* SUB (% r9) (% rax) *)
  0x4c; 0x89; 0x4c; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r9) *)
  0x49; 0x19; 0xda;        (* SBB (% r10) (% rbx) *)
  0x4c; 0x89; 0x54; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r11) *)
  0x49; 0x19; 0xd4;        (* SBB (% r12) (% rdx) *)
  0x4c; 0x89; 0x64; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r12) *)
  0x49; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xe0;
                           (* MOV (% r8) (Imm64 (word 16140901064495857664)) *)
  0x4c; 0x03; 0x44; 0x24; 0x78;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,120))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm32 (word 4294967295)) *)
  0x4c; 0x13; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,128))) *)
  0x49; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r10) (Imm32 (word 536870911)) *)
  0x4c; 0x13; 0x94; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,136))) *)
  0x49; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x20;
                           (* MOV (% r11) (Imm64 (word 2305843009213693952)) *)
  0x4c; 0x13; 0x9c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,144))) *)
  0x49; 0xbc; 0x00; 0x00; 0x00; 0xe0; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r12) (Imm64 (word 2305843008676823040)) *)
  0x4c; 0x13; 0xa4; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0xc1; 0xe8; 0x20;  (* SHR (% r8) (Imm8 (word 32)) *)
  0x49; 0x01; 0xd9;        (* ADD (% r9) (% rbx) *)
  0x4d; 0x11; 0xc2;        (* ADC (% r10) (% r8) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0x48; 0x21; 0xc2;        (* AND (% rdx) (% rax) *)
  0x49; 0x29; 0xc1;        (* SUB (% r9) (% rax) *)
  0x4c; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r9) *)
  0x49; 0x19; 0xda;        (* SBB (% r10) (% rbx) *)
  0x4c; 0x89; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r11) *)
  0x49; 0x19; 0xd4;        (* SBB (% r12) (% rdx) *)
  0x4c; 0x89; 0xa4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r12) *)
  0x48; 0x8b; 0xb4; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,184))) *)
  0x4c; 0x8b; 0x24; 0x24;  (* MOV (% r12) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x28;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,40))) *)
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
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rbp) *)
  0x4c; 0x89; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% r9) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,208))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,208))) *)
  0x49; 0x0f; 0xaf; 0xd2;  (* IMUL (% rdx) (% r10) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x0f; 0xaf; 0x94; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* IMUL (% r10) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x01; 0xd5;        (* ADD (% rbp) (% r10) *)
  0x48; 0x89; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rcx) *)
  0x48; 0x89; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rbp) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,208))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,208))) *)
  0x49; 0x0f; 0xaf; 0xd1;  (* IMUL (% rdx) (% r9) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x0f; 0xaf; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* IMUL (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x48; 0x89; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rcx) *)
  0x48; 0x89; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rax) *)
  0x48; 0x89; 0x9c; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rbx) *)
  0x48; 0x89; 0xac; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rbp) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x0f; 0xaf; 0xc8;  (* IMUL (% rcx) (% rax) *)
  0x48; 0x8b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,208))) *)
  0x48; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% rbx) *)
  0x48; 0x01; 0xd1;        (* ADD (% rcx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* IMUL (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x0f; 0xaf; 0x9c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbx) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x48; 0x8b; 0x9c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% rbp) *)
  0x48; 0x8b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,208))) *)
  0x49; 0x0f; 0xaf; 0xd1;  (* IMUL (% rdx) (% r9) *)
  0x48; 0x01; 0xd3;        (* ADD (% rbx) (% rdx) *)
  0x48; 0x0f; 0xaf; 0xac; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* IMUL (% rbp) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x0f; 0xaf; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* IMUL (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x01; 0xcd;        (* ADD (% rbp) (% r9) *)
  0x4b; 0x8d; 0x74; 0x1b; 0x01;
                           (* LEA (% rsi) (%%%% (r11,0,r11,&1)) *)
  0x49; 0x89; 0xc8;        (* MOV (% r8) (% rcx) *)
  0x49; 0x89; 0xc2;        (* MOV (% r10) (% rax) *)
  0x49; 0x89; 0xdc;        (* MOV (% r12) (% rbx) *)
  0x49; 0x89; 0xee;        (* MOV (% r14) (% rbp) *)
  0x48; 0x89; 0xb4; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% rsi) *)
  0x48; 0xff; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* DEC (Memop Quadword (%% (rsp,176))) *)
  0x0f; 0x85; 0x36; 0xed; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294962486)) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x28;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,40))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x4d; 0x21; 0xc1;        (* AND (% r9) (% r8) *)
  0x49; 0xf7; 0xd9;        (* NEG (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x49; 0x29; 0xd1;        (* SUB (% r9) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x64; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r13) *)
  0x4c; 0x89; 0x74; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r14) *)
  0x4c; 0x89; 0x7c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r15) *)
  0x4c; 0x89; 0x4c; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r9) *)
  0x49; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xe0;
                           (* MOV (% r8) (Imm64 (word 16140901064495857664)) *)
  0x4c; 0x03; 0x44; 0x24; 0x50;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm32 (word 4294967295)) *)
  0x4c; 0x13; 0x4c; 0x24; 0x58;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x49; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r10) (Imm32 (word 536870911)) *)
  0x4c; 0x13; 0x54; 0x24; 0x60;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,96))) *)
  0x49; 0xbb; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x20;
                           (* MOV (% r11) (Imm64 (word 2305843009213693952)) *)
  0x4c; 0x13; 0x5c; 0x24; 0x68;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,104))) *)
  0x49; 0xbc; 0x00; 0x00; 0x00; 0xe0; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r12) (Imm64 (word 2305843008676823040)) *)
  0x4c; 0x13; 0x64; 0x24; 0x70;
                           (* ADC (% r12) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0xc1; 0xe8; 0x20;  (* SHR (% r8) (Imm8 (word 32)) *)
  0x49; 0x01; 0xd9;        (* ADD (% r9) (% rbx) *)
  0x4d; 0x11; 0xc2;        (* ADC (% r10) (% r8) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xba; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm64 (word 18446744069414584321)) *)
  0x48; 0x21; 0xc2;        (* AND (% rdx) (% rax) *)
  0x49; 0x29; 0xc1;        (* SUB (% r9) (% rax) *)
  0x4c; 0x89; 0x4c; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r9) *)
  0x49; 0x19; 0xda;        (* SBB (% r10) (% rbx) *)
  0x4c; 0x89; 0x54; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r11) *)
  0x49; 0x19; 0xd4;        (* SBB (% r12) (% rdx) *)
  0x4c; 0x89; 0x64; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r12) *)
  0x4c; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x58;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x60;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x68;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,104))) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x8d; 0x48; 0xfe;  (* LEA (% rcx) (%% (rax,18446744073709551614)) *)
  0x48; 0x8d; 0x53; 0xff;  (* LEA (% rdx) (%% (rbx,18446744073709551615)) *)
  0x48; 0xf7; 0xd3;        (* NOT (% rbx) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x4c; 0x11; 0xcb;        (* ADC (% rbx) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x4c; 0x11; 0xda;        (* ADC (% rdx) (% r11) *)
  0x49; 0x0f; 0x43; 0xc0;  (* CMOVAE (% rax) (% r8) *)
  0x49; 0x0f; 0x43; 0xd9;  (* CMOVAE (% rbx) (% r9) *)
  0x49; 0x0f; 0x43; 0xca;  (* CMOVAE (% rcx) (% r10) *)
  0x49; 0x0f; 0x43; 0xd3;  (* CMOVAE (% rdx) (% r11) *)
  0x48; 0x8b; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x89; 0x5f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rcx) *)
  0x48; 0x89; 0x57; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rdx) *)
  0x48; 0x81; 0xc4; 0xf0; 0x00; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 240)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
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

(* generated by gen/offsets.py: offsets in the trimmed code *)
let dmul_off_top = 348;;
let dmul_off_found = 381;;
let dmul_off_startg = 439;;
let dmul_off_loop = 531;;
let dmul_off_some = 582;;
let dmul_off_gdigit = 731;;
let dmul_off_done = 903;;
let dmul_off_fallback = 949;;
let dmul_off_recode16 = 1020;;
let dmul_off_recode16_loop = 1060;;
let dmul_off_fb = 14336;;
let dmul_off_jsm = 1148;;
let dmul_textsize = 33082;;

(* ------------------------------------------------------------------------- *)
(* The code: the main code and the local routine recode16 (listed in         *)
(* p256_montjscalarmuldouble_VARIABLE_TIME_main_body), then the copy of the  *)
(* local routines of p256_montjscalarmul (the bytes of                       *)
(* p256_montjscalarmul_routines_mc), padding, and the copy of the previous   *)
(* version of this function (listed in                                       *)
(* p256_montjscalarmuldouble_VARIABLE_TIME_fb_body, whose table address is   *)
(* this function's table).                                                   *)
(* ------------------------------------------------------------------------- *)

let dmul_jsm_bytes =
  map (fun t -> Num.int_of_num(dest_numeral(rand t)))
      (dest_list(rhs(concl p256_montjscalarmul_routines_mc)));;

(* The data constants are named after their symbols, as usual, except that
   the whole read-only section (the relocations are relative to it) is named
   after this function rather than WHOLE_READONLY, whose data constant
   p256_montjscalarmul defines too. *)

let dmul_symbol_name str =
  (if str = "WHOLE_READONLY" then "p256_montjscalarmuldouble_VARIABLE_TIME_rodata"
   else str) ^ "_data";;

let p256_montjscalarmuldouble_VARIABLE_TIME_body :
  'a. int list -> (int list -> 'a) -> (string * int -> 'a) -> 'a list =
  fun prefix b ADDR ->
    p256_montjscalarmuldouble_VARIABLE_TIME_main_body prefix b ADDR @
    [b(dmul_jsm_bytes @ dmul_pad_fb)] @
    p256_montjscalarmuldouble_VARIABLE_TIME_fb_body [] b ADDR;;

let p256_montjscalarmuldouble_VARIABLE_TIME_mc,
    (p256_montjscalarmuldouble_VARIABLE_TIME_table_data::_) =
  define_assert_relocs_from_elf ~map_symbol_name:dmul_symbol_name
    "p256_montjscalarmuldouble_VARIABLE_TIME_mc"
    "x86/p256/p256_montjscalarmuldouble_VARIABLE_TIME.o"
    (fun b ADDR -> p256_montjscalarmuldouble_VARIABLE_TIME_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p256_montjscalarmuldouble_VARIABLE_TIME_tmc =
  define_trimmed "p256_montjscalarmuldouble_VARIABLE_TIME_tmc"
    p256_montjscalarmuldouble_VARIABLE_TIME_mc;;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC =
  X86_MK_EXEC_RULE p256_montjscalarmuldouble_VARIABLE_TIME_tmc;;

(* ------------------------------------------------------------------------- *)
(* The copy of the previous version as its own relocatable code, at offset   *)
(* dmul_off_fb of the trimmed code, and the first 4096 bytes of the table,   *)
(* which it uses (its definitions and proofs below are those of the previous *)
(* version for this code). The table of G (the first 16384 bytes of the      *)
(* table) and the table program of p256_montjscalarmul after it.             *)
(* ------------------------------------------------------------------------- *)

let dmul_text,dmul_constants,dmul_rel =
  load_elf_x86 (load_file "x86/p256/p256_montjscalarmuldouble_VARIABLE_TIME.o");;

let dmul_fb_off = dmul_off_fb + 4;;

let p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc,_ =
  let msn = dmul_symbol_name in
  let constants = map (fun (name,y) -> (msn name,y)) dmul_constants in
  let rel = filter (fun (_,(a,_,_)) ->
                     dmul_fb_off <= a && a < dmul_fb_off + 0x4936)
                   dmul_rel in
  let rel = map (fun (t,(a,name,c)) -> (t,(a - dmul_fb_off,msn name,c))) rel in
  define_assert_relocs "p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc"
    (term_of_relocs_x86 (Bytes.sub dmul_text dmul_fb_off 0x4936,constants,rel))
    (fun b ADDR -> p256_montjscalarmuldouble_VARIABLE_TIME_fb_body [] b ADDR) [];;

let p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data =
  define_word_list "p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data"
   (term_of_bytes (Bytes.sub (snd(hd dmul_constants)) 0 4096));;

let p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data =
  define_word_list "p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data"
   (term_of_bytes (Bytes.sub (snd(hd dmul_constants)) 0 16384));;

let P256_DMUL_FB_EXEC =
  X86_MK_EXEC_RULE p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc;;

(* ========================================================================= *)
(* The local point additions of p256_montjscalarmuldouble_VARIABLE_TIME      *)
(* with their field multiplications and squarings as calls of the local      *)
(* copies: the routines blob, verbatim copies of the definitions and lemmas  *)
(* of the library point-operation proofs that their proofs use, and the      *)
(* correctness theorems of the local routines.                               *)
(* ========================================================================= *)

let p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc =
  define_word_list "p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc"
   (term_of_bytes (Bytes.sub dmul_text (dmul_fb_off + 0xc64) (0x493a - 0xc68)));;

let p256_dmcm_r =
  mk_p256_dmc_routines
    p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc;;

(* Definitions and lemmas copied verbatim from the library proofs. *)

(* --- from p256_montjmixadd.ml --- *)

let weierstrass_of_affine_p256 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_256)
                           (x rem &p_256,y rem &p_256,&1 rem &p_256) =
   SOME(x rem &p_256,y rem &p_256)`,
  MP_TAC(ISPEC `integer_mod_ring p_256` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_256; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let weierstrass_of_jacobian_p256_add = prove
 (`!P1 P2 x1 y1 z1 x2 y2 z2 x3 y3 z3.
        ~(weierstrass_of_jacobian (integer_mod_ring p_256)
           (x1 rem &p_256,y1 rem &p_256,z1 rem &p_256) =
          weierstrass_of_jacobian (integer_mod_ring p_256)
           (x2 rem &p_256,y2 rem &p_256,z2 rem &p_256)) /\
        jacobian_add_unexceptional nistp256
         (x1 rem &p_256,y1 rem &p_256,z1 rem &p_256)
         (x2 rem &p_256,y2 rem &p_256,z2 rem &p_256) =
        (x3 rem &p_256,y3 rem &p_256,z3 rem &p_256)
        ==> weierstrass_of_jacobian (integer_mod_ring p_256)
                (x1 rem &p_256,y1 rem &p_256,z1 rem &p_256) = P1 /\
            weierstrass_of_jacobian (integer_mod_ring p_256)
                (x2 rem &p_256,y2 rem &p_256,z2 rem &p_256) = P2
            ==> weierstrass_of_jacobian (integer_mod_ring p_256)
                  (x3 rem &p_256,y3 rem &p_256,z3 rem &p_256) =
                group_mul p256_group P1 P2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[nistp256; P256_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ALL_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
      rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_256; b_256] THEN CONV_TAC INT_REDUCE_CONV);;


(* ========================================================================= *)
(* The call-based local point additions of                                   *)
(* p256_montjscalarmuldouble_VARIABLE_TIME (field multiplications and *)
(* squarings as calls of the local montmul / montsqr copies): correctness    *)
(* theorems on the routines blob.                                            *)
(* ========================================================================= *)

(* The calls of the local bignum_montmul_p256 (blob offset 0x387a) and
   bignum_montsqr_p256 (0x3abc), with their frame-sharpened subroutine
   theorems. *)

let P256_DMUL_MONTMUL_SHARP =
  X86_SIMD_SHARPEN_RULE BIGNUM_MONTMUL_P256_NOIBT_SUBROUTINE_CORRECT
  (X86_PROMOTE_RETURN_STACK_TAC bignum_montmul_p256_tmc
    BIGNUM_MONTMUL_P256_CORRECT `[RBX; R12; R13; R14; R15]` 40);;

let P256_DMCM_MUL_TAC =
  X86_SUBROUTINE_SIM_TAC
   (p256_dmcm_r.p256_dmc_mc,p256_dmcm_r.p256_dmc_exec,0x387a,
    bignum_montmul_p256_tmc,P256_DMUL_MONTMUL_SHARP)
  [`read RDI s`; `read RSI s`; `read RDX s`;
   `read(memory :> bytes(read RSI s,8 * 4)) s`;
   `read(memory :> bytes(read RDX s,8 * 4)) s`;
   `pc + 0x387a`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let P256_DMCM_SQR_TAC =
  let th =
    X86_SIMD_SHARPEN_RULE BIGNUM_MONTSQR_P256_NOIBT_SUBROUTINE_CORRECT
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montsqr_p256_tmc
      BIGNUM_MONTSQR_P256_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 48) in
  X86_SUBROUTINE_SIM_TAC
   (p256_dmcm_r.p256_dmc_mc,p256_dmcm_r.p256_dmc_exec,0x3abc,
    bignum_montsqr_p256_tmc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 4)) s`;
   `pc + 0x3abc`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let P256_DMCM_ACTIONS_TAC =
  P256_DMC_ACTIONS_TAC p256_dmcm_r.p256_dmc_exec 56
    P256_DMCM_MUL_TAC P256_DMCM_SQR_TAC;;

(* ------------------------------------------------------------------------- *)
(* p256_montjadd: 324 instructions; entry 10 steps, then the actions,    *)
(* then 75 steps (multiplex, stores, exit).                         *)
(* ------------------------------------------------------------------------- *)

let p256_dmcm_add_lvs =
 ["x_1",[`RSI`;`0`];
  "y_1",[`RSI`;`32`];
  "z_1",[`RSI`;`64`];
  "x_2",[`RBP`;`0`];
  "y_2",[`RBP`;`32`];
  "z_2",[`RBP`;`64`];
  "x_3",[`RDI`;`0`];
  "y_3",[`RDI`;`32`];
  "z_3",[`RDI`;`64`];
  "z1sq",[`RSP`;`0`];
  "ww",[`RSP`;`0`];
  "resx",[`RSP`;`0`];
  "yd",[`RSP`;`32`];
  "y2a",[`RSP`;`32`];
  "x2a",[`RSP`;`64`];
  "zzx2",[`RSP`;`64`];
  "zz",[`RSP`;`96`];
  "t1",[`RSP`;`96`];
  "t2",[`RSP`;`128`];
  "x1a",[`RSP`;`128`];
  "zzx1",[`RSP`;`128`];
  "resy",[`RSP`;`128`];
  "xd",[`RSP`;`160`];
  "z2sq",[`RSP`;`160`];
  "resz",[`RSP`;`160`];
  "y1a",[`RSP`;`192`]];;

let P256_DMCM_ADD_SUB_P256_TAC =
  P256_DMC_SUB_P256_TAC p256_dmcm_r p256_dmcm_add_lvs;;

let p256_dmcm_add_body =
  [Dmc256steps 3; Dmc256sqr("z1sq",0); Dmc256steps 5; Dmc256sqr("z2sq",160);
   Dmc256steps 6; Dmc256mul("y1a",192); Dmc256steps 6; Dmc256mul("y2a",32);
   Dmc256steps 6; Dmc256mul("x2a",64); Dmc256steps 6; Dmc256mul("x1a",128);
   Dmc256steps 6; Dmc256mul("y2a",32); Dmc256steps 6; Dmc256mul("y1a",192);
   Dmc256steps 2; Dmc256macro(P256_DMCM_ADD_SUB_P256_TAC,["xd";"x2a";"x1a"]);
   Dmc256macro(P256_DMCM_ADD_SUB_P256_TAC,["yd";"y2a";"y1a"]); Dmc256steps 3;
   Dmc256sqr("zz",96); Dmc256steps 5; Dmc256sqr("ww",0); Dmc256steps 6;
   Dmc256mul("zzx1",128); Dmc256steps 6; Dmc256mul("zzx2",64); Dmc256steps 2;
   Dmc256macro(P256_DMCM_ADD_SUB_P256_TAC,["resx";"ww";"zzx1"]);
   Dmc256macro(P256_DMCM_ADD_SUB_P256_TAC,["t1";"zzx2";"zzx1"]);
   Dmc256steps 4; Dmc256mul("xd",160); Dmc256steps 2;
   Dmc256macro(P256_DMCM_ADD_SUB_P256_TAC,["resx";"resx";"zzx2"]);
   Dmc256macro(P256_DMCM_ADD_SUB_P256_TAC,["t2";"zzx1";"resx"]);
   Dmc256steps 4; Dmc256mul("t1",96); Dmc256steps 6; Dmc256mul("resz",160);
   Dmc256steps 6; Dmc256mul("t2",128); Dmc256steps 2;
   Dmc256macro(P256_DMCM_ADD_SUB_P256_TAC,["resy";"t2";"t1"])];;

let P256_DMCM_ADD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  REWRITE_TAC[WORD_BITWISE_RULE
    `word_or (word_or x0 x2) (word_or x1 x3) =
     word_or x0 (word_or x1 (word_or x2 x3))`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_p256; tripled] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_256] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_256]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN

  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; INT_OF_NUM_EQ; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(GEN_ALL(SPEC `[x0:int64;x1;x2;x3]` BIGNUM_OF_WORDLIST_EQ_0)) THEN
  ASM_REWRITE_TAC[ALL; GSYM INT_OF_NUM_EQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ASM_CASES_TAC [`&z1:int = &0`; `&z2:int = &0`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 256`)] THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["P1"; "P2"] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_REM_ZERO;
                    GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P256_GROUP; weierstrass_add];
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P1" THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P256_GROUP; weierstrass_add];
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P2" THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P256_GROUP; weierstrass_add];
    ALL_TAC] THEN

  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma)
   [`z2:num`; `y2:num`; `x2:num`; `z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_256 (2 EXP 256) * x1`;
    `y1d = inverse_mod p_256 (2 EXP 256) * y1`;
    `z1d = inverse_mod p_256 (2 EXP 256) * z1`;
    `x2d = inverse_mod p_256 (2 EXP 256) * x2`;
    `y2d = inverse_mod p_256 (2 EXP 256) * y2`;
    `z2d = inverse_mod p_256 (2 EXP 256) * z2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl))) THEN
  REWRITE_TAC[IMP_IMP] THEN
  SUBGOAL_THEN `~(&z1d rem &p_256 = &0) /\ ~(&z2d rem &p_256 = &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~(&z1:int = &0)`; UNDISCH_TAC `~(&z2:int = &0)`] THEN
    ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p256_add THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM]) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "P2" THEN REWRITE_TAC[weierstrass_of_jacobian] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; OPTION_DISTINCT];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp256;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let P256_DMCM_ADD_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `z2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 344 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst p256_dmcm_r.p256_dmc_exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC p256_dmcm_r.p256_dmc_exec (1--10) THEN
  P256_DMCM_ACTIONS_TAC p256_dmcm_add_body THEN
  W(fun (asl,w) ->
    let k = p256_dmc_state_num (asl,w) in
    let sv = mk_var("s"^string_of_int k,`:x86state`) in
    let rd a = subst [a,`a:int64`; sv,`s:x86state`]
                 `read (memory :> bytes(a,8 * 4)) s` in
    BIGNUM_LDIGITIZE_TAC "x1_" (rd `p1:int64`) THEN
    BIGNUM_LDIGITIZE_TAC "y1_" (rd `word_add p1 (word 32):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "z1_" (rd `word_add p1 (word 64):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "x2_" (rd `p2:int64`) THEN
    BIGNUM_LDIGITIZE_TAC "y2_" (rd `word_add p2 (word 32):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "z2_" (rd `word_add p2 (word 64):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resx_"
     (rd `word_add stackpointer (word 56):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resy_"
     (rd `word_add stackpointer (word 184):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resz_"
     (rd `word_add stackpointer (word 216):int64`) THEN
    X86_STEPS_TAC p256_dmcm_r.p256_dmc_exec ((k+1)--(k+75)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMCM_ADD_POINT_TAC ("s"^string_of_int(k+75)));;

(* ------------------------------------------------------------------------- *)
(* The extra lemmas for the case P1 = P2 of the strong mixed addition.       *)
(* ------------------------------------------------------------------------- *)

let mixstrong_remcong = prove
 (`!x y p:int. x = y rem p ==> (x == y) (mod p)`,
  SIMP_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

(*** The algebra, with i = 1/R where R is the Montgomery radix ***)

let mixstrong_ringlemma = prove
 (`!i r p x1 x2 z1 zp2 x2a xd resz:int.
        (i * r == &1) (mod p) /\
        (i * x1 == (i * x2) * (i * z1) pow 2) (mod p) /\
        (zp2 == i * z1 pow 2) (mod p) /\
        (x2a == i * zp2 * x2) (mod p) /\
        (xd == x2a - x1) (mod p) /\
        (resz == i * xd * z1) (mod p)
        ==> (resz == &0) (mod p)`,
  CONV_TAC INTEGER_RULE);;

(*** If a Montgomery-Jacobian triple and a Montgomery affine pair ***)
(*** represent the same point, then z1 <> 0 and x1 == x2 * z1^2   ***)
(*** in the decoded (Montgomery) domain                           ***)

let mixstrong_samelemma = prove
 (`!P x1 y1 z1 x2 y2.
        represents_p256 P (x1,y1,z1) /\ represents2_p256 P (x2,y2)
        ==> ~(z1 = 0) /\
            (&(inverse_mod p_256 (2 EXP 256) * x1):int ==
             &(inverse_mod p_256 (2 EXP 256) * x2) *
             &(inverse_mod p_256 (2 EXP 256) * z1) pow 2) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents_p256; represents2_p256; tripled; paired;
              montgomery_decode] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o last o CONJUNCTS) (SUBST1_TAC o SYM o last o CONJUNCTS)) THEN
  REWRITE_TAC[GSYM weierstrass_of_affine_p256] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256] THEN
    REWRITE_TAC[jacobian_point; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
    REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&1 rem &p_256 = &1` ASSUME_TAC THENL
   [REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES; INT_POW_ONE;
                  INT_MUL_RID; INT_REM_REM; INT_OF_NUM_EQ; ARITH_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO]);;

(*** The specific chain of field operations computing resz ***)

let mixstrong_reszlemma = prove
 (`!x1 x2 z1 zp2 x2a xd resz.
        (&(inverse_mod p_256 (2 EXP 256) * x1):int ==
         &(inverse_mod p_256 (2 EXP 256) * x2) *
         &(inverse_mod p_256 (2 EXP 256) * z1) pow 2) (mod &p_256) /\
        &zp2 = &(inverse_mod p_256 (2 EXP 256) * z1 EXP 2) rem &p_256 /\
        &x2a = &(inverse_mod p_256 (2 EXP 256) * zp2 * x2) rem &p_256 /\
        &xd = (&x2a - &x1) rem &p_256 /\
        &resz = &(inverse_mod p_256 (2 EXP 256) * xd * z1) rem &p_256
        ==> (&resz:int == &0) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o MATCH_MP mixstrong_remcong))) THEN
  MATCH_MP_TAC mixstrong_ringlemma THEN
  MAP_EVERY EXISTS_TAC
   [`&(inverse_mod p_256 (2 EXP 256)):int`; `(&2:int) pow 256`;
    `&x1:int`; `&x2:int`; `&z1:int`; `&zp2:int`; `&x2a:int`; `&xd:int`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The extra part of the strong specification. At the final state of the     *)
(* main proof, this proves                                                   *)
(*                                                                           *)
(*   P1 = P2                                                                 *)
(*   ==> represents_p256 P1 (x1,y1,z1) /\ represents2_p256 P2 (x2,y2)        *)
(*       ==> (z coordinate of the output) = 0                                *)
(*                                                                           *)
(* The output z coordinate is resz = montmul(xd,z1), where xd = x2a - x1 and *)
(* x2a = montmul(montsqr(z1),x2), and z1 <> 0 so the final multiplexing      *)
(* selects resz. When P1 = P2, x1 == x2 * z1^2 in the decoded domain, so     *)
(* xd == 0 and resz == 0 (mod p_256), and resz < p_256.                      *)
(* ------------------------------------------------------------------------- *)

let MIXSTRONG_SAMEPOINT_TAC =
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP mixstrong_samelemma th) THEN MP_TAC th) THEN
  REWRITE_TAC[represents_p256; represents2_p256; tripled; paired] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_256] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_256]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3]` BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_256:int` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_SUB_RZERO; INT_ABS_NUM; INT_OF_NUM_LT] THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC mixstrong_reszlemma THEN
    MAP_EVERY EXISTS_TAC
     [`x1:num`; `x2:num`; `z1:num`; `zp2:num`; `x2a:num`; `xd:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* p256_montjmixadd: 281 instructions; entry 10 steps, then the      *)
(* actions, then 61 steps (multiplex, stores, exit).            *)
(* ------------------------------------------------------------------------- *)

let p256_dmcm_mixadd_lvs =
 ["x_1",[`RSI`;`0`];
  "y_1",[`RSI`;`32`];
  "z_1",[`RSI`;`64`];
  "x_2",[`RBP`;`0`];
  "y_2",[`RBP`;`32`];
  "x_3",[`RDI`;`0`];
  "y_3",[`RDI`;`32`];
  "z_3",[`RDI`;`64`];
  "zp2",[`RSP`;`0`];
  "ww",[`RSP`;`0`];
  "resx",[`RSP`;`0`];
  "yd",[`RSP`;`32`];
  "y2a",[`RSP`;`32`];
  "x2a",[`RSP`;`64`];
  "zzx2",[`RSP`;`64`];
  "zz",[`RSP`;`96`];
  "t1",[`RSP`;`96`];
  "t2",[`RSP`;`128`];
  "zzx1",[`RSP`;`128`];
  "resy",[`RSP`;`128`];
  "xd",[`RSP`;`160`];
  "resz",[`RSP`;`160`]];;

let P256_DMCM_MIXADD_SUB_P256_TAC =
  P256_DMC_SUB_P256_TAC p256_dmcm_r p256_dmcm_mixadd_lvs;;

let p256_dmcm_mixadd_body =
  [Dmc256steps 3; Dmc256sqr("zp2",0); Dmc256steps 6; Dmc256mul("y2a",32);
   Dmc256steps 6; Dmc256mul("x2a",64); Dmc256steps 6; Dmc256mul("y2a",32);
   Dmc256steps 2;
   Dmc256macro(P256_DMCM_MIXADD_SUB_P256_TAC,["xd";"x2a";"x_1"]);
   Dmc256macro(P256_DMCM_MIXADD_SUB_P256_TAC,["yd";"y2a";"y_1"]);
   Dmc256steps 3; Dmc256sqr("zz",96); Dmc256steps 5; Dmc256sqr("ww",0);
   Dmc256steps 6; Dmc256mul("zzx1",128); Dmc256steps 6; Dmc256mul("zzx2",64);
   Dmc256steps 2;
   Dmc256macro(P256_DMCM_MIXADD_SUB_P256_TAC,["resx";"ww";"zzx1"]);
   Dmc256macro(P256_DMCM_MIXADD_SUB_P256_TAC,["t1";"zzx2";"zzx1"]);
   Dmc256steps 4; Dmc256mul("resz",160); Dmc256steps 2;
   Dmc256macro(P256_DMCM_MIXADD_SUB_P256_TAC,["resx";"resx";"zzx2"]);
   Dmc256macro(P256_DMCM_MIXADD_SUB_P256_TAC,["t2";"zzx1";"resx"]);
   Dmc256steps 4; Dmc256mul("t1",96); Dmc256steps 6; Dmc256mul("t2",128);
   Dmc256steps 2;
   Dmc256macro(P256_DMCM_MIXADD_SUB_P256_TAC,["resy";"t2";"t1"])];;

let P256_DMCM_MIXADD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  REWRITE_TAC[WORD_BITWISE_RULE
    `word_or (word_or x0 x2) (word_or x1 x3) =
     word_or x0 (word_or x1 (word_or x2 x3))`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[TAUT
    `(a /\ b ==> (~q ==> r) /\ (q ==> s)) <=>
     (a /\ b /\ ~q ==> r) /\ (q ==> a /\ b ==> s)`] THEN
  CONJ_TAC THENL [ALL_TAC; MIXSTRONG_SAMEPOINT_TAC] THEN

  (*** The case ~(P1 = P2), exactly as in P256_MONTJMIXADD_CORRECT ***)

  REWRITE_TAC[represents_p256; represents2_p256; tripled; paired] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_256] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_256]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; INT_OF_NUM_EQ; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3]` BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL; GSYM INT_OF_NUM_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONJ_TAC THENL [REWRITE_TAC[p_256] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[p_256] THEN
    CONV_TAC(LAND_CONV(funpow 3 RAND_CONV
     (ONCE_DEPTH_CONV INVERSE_MOD_CONV))) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    ONCE_REWRITE_TAC[GSYM MOD_MOD_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    REWRITE_TAC[GSYM p_256; GSYM(NUM_REDUCE_CONV `2 EXP 256`)] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_p256] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P256_GROUP; weierstrass_add];
    ALL_TAC] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma)
   [`y2:num`; `x2:num`; `z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_256 (2 EXP 256) * x1`;
    `y1d = inverse_mod p_256 (2 EXP 256) * y1`;
    `z1d = inverse_mod p_256 (2 EXP 256) * z1`;
    `x2d = inverse_mod p_256 (2 EXP 256) * x2`;
    `y2d = inverse_mod p_256 (2 EXP 256) * y2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_p256]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p256_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp256;
                  INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(&z1d rem &p_256 = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(&z1:int = &0)` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_256] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let P256_DMCM_MIXADD_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 312 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst p256_dmcm_r.p256_dmc_exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC p256_dmcm_r.p256_dmc_exec (1--10) THEN
  P256_DMCM_ACTIONS_TAC p256_dmcm_mixadd_body THEN
  W(fun (asl,w) ->
    let k = p256_dmc_state_num (asl,w) in
    let sv = mk_var("s"^string_of_int k,`:x86state`) in
    let rd a = subst [a,`a:int64`; sv,`s:x86state`]
                 `read (memory :> bytes(a,8 * 4)) s` in
    BIGNUM_LDIGITIZE_TAC "z1_" (rd `word_add p1 (word 64):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "x2_" (rd `p2:int64`) THEN
    BIGNUM_LDIGITIZE_TAC "y2_" (rd `word_add p2 (word 32):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resx_"
     (rd `word_add stackpointer (word 56):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resy_"
     (rd `word_add stackpointer (word 184):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resz_"
     (rd `word_add stackpointer (word 216):int64`) THEN
    X86_STEPS_TAC p256_dmcm_r.p256_dmc_exec ((k+1)--(k+61)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMCM_MIXADD_POINT_TAC ("s"^string_of_int(k+61)));;

let P256_DMUL_LOCAL_MONTJADD_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 344),344))
            [(word pc,
              LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc);
             (p1,96); (p2,96)] /\
        ALL (nonoverlapping (p3,96))
            [(word pc,
              LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc);
             (word_sub stackpointer (word 344),352)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  bignum_triple_from_memory (p1,4) s = t1 /\
                  bignum_triple_from_memory (p2,4) s = t2)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P1 P2. represents_p256 P1 t1 /\ represents_p256 P2 t2 /\
                          (P1 = P2 ==> P2 = NONE)
                          ==> represents_p256 (group_mul p256_group P1 P2)
                               (bignum_triple_from_memory(p3,4) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,96);
                      memory :> bytes(word_sub stackpointer (word 344),344)])`,
  P256_DMCM_ADD_TAC);;

let P256_DMUL_LOCAL_MONTJMIXADD_STRONG_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 312),312))
            [(word pc,
              LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc);
             (p1,96); (p2,64)] /\
        ALL (nonoverlapping (p3,96))
            [(word pc,
              LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc);
             (word_sub stackpointer (word 312),320)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc /\
                  read RIP s = word(pc + 0x1ced) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  bignum_triple_from_memory (p1,4) s = t1 /\
                  bignum_pair_from_memory (p2,4) s = t2)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P1 P2. represents_p256 P1 t1 /\
                          represents2_p256 P2 t2
                          ==> (~(P1 = P2)
                               ==> represents_p256 (group_mul p256_group P1 P2)
                                    (bignum_triple_from_memory(p3,4) s)) /\
                              (P1 = P2
                               ==> bignum_from_memory
                                     (word_add p3 (word 64),4) s = 0))
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,96);
                      memory :> bytes(word_sub stackpointer (word 312),312)])`,
  P256_DMCM_MIXADD_TAC);;

(* ========================================================================= *)
(* The local wNAF recoding and checked mixed addition subroutines, with the  *)
(* simulation tactics for all the local subroutines.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The local wNAF recoding subroutine. Its functional correctness and memory *)
(* safety are proved together, since the memory safety of the table lookups  *)
(* in the main loop depends on the digits; the plain correctness form        *)
(* follows. It is a leaf subroutine: the only stack access is the read of    *)
(* the return address.                                                       *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_LOCAL_RECODE_MEMSAFE = prove
 (`!out sc w k pc tables stackpointer returnaddress e.
        2 <= w /\ w <= 8 /\ k < 2 EXP 256 /\
        nonoverlapping (out,257) (word pc,0x4936) /\
        nonoverlapping (out,257) (sc,40) /\
        nonoverlapping (out,257) (stackpointer,8)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                 (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
                  read RIP s = word(pc + 0x9d4) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RDI s = out /\ read RSI s = sc /\ read RDX s = word w /\
                  bignum_from_memory (sc,5) s = k /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  read (memory :> bytes(out,257)) s =
                  p256_wnaf_bytes w k 257 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,40; out,257; stackpointer,8]
                                          [out,257])
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,257)])`,
  P256_DMC_RECODE_MEMSAFE_TAC
    P256_DMUL_FB_EXEC 0x9d4);;

let P256_DMUL_LOCAL_RECODE_CORRECT = prove
 (`!out sc w k pc tables stackpointer returnaddress.
        2 <= w /\ w <= 8 /\ k < 2 EXP 256 /\
        nonoverlapping (out,257) (word pc,0x4936) /\
        nonoverlapping (out,257) (sc,40) /\
        nonoverlapping (out,257) (stackpointer,8)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                 (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
                  read RIP s = word(pc + 0x9d4) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RDI s = out /\ read RSI s = sc /\ read RDX s = word w /\
                  bignum_from_memory (sc,5) s = k)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  read (memory :> bytes(out,257)) s =
                  p256_wnaf_bytes w k 257)
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,257)])`,
  P256_DMC_RECODE_CORRECT_TAC P256_DMUL_LOCAL_RECODE_MEMSAFE);;

(* ------------------------------------------------------------------------- *)
(* Simulation tactics for the local copies of the point and field            *)
(* operations: the point additions with their field multiplications and      *)
(* squarings as calls are simulated by their theorems on the routines blob,  *)
(* the other copies are byte-identical to the standalone functions minus     *)
(* their leading endbr64.                                                    *)
(* ------------------------------------------------------------------------- *)

let dm_tmc' =
  SPECL [`pc:num`; `tables:num`]
    p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc;;

let LOCAL_JADD_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       P256_DMUL_LOCAL_MONTJADD_CORRECT) in
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0xc64,p256_dmcm_r.p256_dmc_mc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 4)) s,
    read(memory :> bytes(word_add (read RSI s) (word 32),8 * 4)) s,
    read(memory :> bytes(word_add (read RSI s) (word 64),8 * 4)) s`;
   `read RDX s`;
   `read(memory :> bytes(read RDX s,8 * 4)) s,
    read(memory :> bytes(word_add (read RDX s) (word 32),8 * 4)) s,
    read(memory :> bytes(word_add (read RDX s) (word 64),8 * 4)) s`;
   `pc + 0xc64`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_JDOUBLE_TAC =
  let baseth =
    X86_SIMD_SHARPEN_RULE P256_MONTJDOUBLE_NOIBT_SUBROUTINE_CORRECT
    (X86_PROMOTE_RETURN_STACK_TAC p256_montjdouble_tmc
      P256_MONTJDOUBLE_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 240) in
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       baseth) in
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0x1300,p256_montjdouble_tmc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 4)) s,
    read(memory :> bytes(word_add (read RSI s) (word 32),8 * 4)) s,
    read(memory :> bytes(word_add (read RSI s) (word 64),8 * 4)) s`;
   `pc + 0x1300`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_JMIXADD_STRONG_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       P256_DMUL_LOCAL_MONTJMIXADD_STRONG_CORRECT) in
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0xc64,p256_dmcm_r.p256_dmc_mc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 4)) s,
    read(memory :> bytes(word_add (read RSI s) (word 32),8 * 4)) s,
    read(memory :> bytes(word_add (read RSI s) (word 64),8 * 4)) s`;
   `read RDX s`;
   `read(memory :> bytes(read RDX s,8 * 4)) s,
    read(memory :> bytes(word_add (read RDX s) (word 32),8 * 4)) s`;
   `pc + 0xc64`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_MONTINV_TAC =
  let th =
    X86_SIMD_SHARPEN_RULE BIGNUM_MONTINV_P256_NOIBT_SUBROUTINE_CORRECT
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montinv_p256_tmc
      BIGNUM_MONTINV_P256_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 288) in
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0x2ecd,bignum_montinv_p256_tmc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 4)) s`;
   `pc + 0x2ecd`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_MONTMUL_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0x44de,bignum_montmul_p256_tmc,P256_DMUL_MONTMUL_SHARP)
  [`read RDI s`; `read RSI s`; `read RDX s`;
   `read(memory :> bytes(read RSI s,8 * 4)) s`;
   `read(memory :> bytes(read RDX s,8 * 4)) s`;
   `pc + 0x44de`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* Simulation of the local recoding and checked addition subroutines, and of
   the code segments proved separately, by their theorems stated for the same
   machine code at the appropriate offsets. *)

let P256_DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 =
  X86_SUBROUTINE_SIM_TAC (dm_tmc',execth,0,dm_tmc',subth) ilist0;;

let LOCAL_RECODE_TAC wtm ktm =
  let th =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P256_DMUL_LOCAL_RECODE_CORRECT in
  P256_DMUL_LOCAL_SIM_TAC (P256_DMUL_FB_EXEC,th)
   [`read RDI s`; `read RSI s`; wtm; ktm; `pc:num`; `tables:num`;
    `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* ------------------------------------------------------------------------- *)
(* The local checked mixed addition subroutine. Stack convention as in the   *)
(* main correctness theorem: the region is (stackpointer,672), the main code *)
(* has RSP = stackpointer + 352, which is where the accumulator is, so after *)
(* the call RSP = stackpointer + 344 with the return address there.          *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_LOCAL_ADDCHK_CORRECT = prove
 (`!tab d idx tx ty x y z pc tables stackpointer returnaddress.
        idx < 64 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,672) (word pc,0x4936) /\
        nonoverlapping (stackpointer,672) (word_add tab (word(64 * idx)),64)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                 (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
                  read RIP s = word(pc + 0xa46) /\
                  read RSP s = word_add stackpointer (word 344) /\
                  read (memory :>
                        bytes64(word_add stackpointer (word 344))) s =
                  returnaddress /\
                  read RDI s = tab /\ read RSI s = iword d /\
                  bignum_from_memory
                    (word_add tab (word(64 * idx)),4) s = tx /\
                  bignum_from_memory
                    (word_add tab (word(64 * idx + 32)),4) s = ty /\
                  bignum_triple_from_memory
                    (word_add stackpointer (word 352),4) s = (x,y,z))
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 352) /\
                  !Q E. Q IN group_carrier p256_group /\
                        represents_p256 Q (x,y,z) /\
                        E IN group_carrier p256_group /\
                        represents2_p256 E (tx,ty)
                        ==> represents_p256
                              (group_mul p256_group Q
                                (if d < &0 then group_inv p256_group E
                                 else E))
                              (bignum_triple_from_memory
                                 (word_add stackpointer (word 352),4) s))
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI;
                         R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(stackpointer,672)])`,
  P256_DMC_ADDCHK_CORRECT_TAC
   P256_DMUL_FB_EXEC 344
   p256_dmul_mont_representation
   (LOCAL_JMIXADD_STRONG_TAC,LOCAL_MONTMUL_TAC,LOCAL_JDOUBLE_TAC));;

let LOCAL_ADDCHK_TAC dtm idxtm txtm tytm =
  let th =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ]
         P256_DMUL_LOCAL_ADDCHK_CORRECT)) in
  P256_DMUL_LOCAL_SIM_TAC (P256_DMUL_FB_EXEC,th)
   [`read RDI s`; dtm; idxtm; txtm; tytm;
    `read(memory :> bytes(word_add (read RSP s) (word 8),8 * 4)) s`;
    `read(memory :> bytes(word_add (read RSP s) (word 40),8 * 4)) s`;
    `read(memory :> bytes(word_add (read RSP s) (word 72),8 * 4)) s`;
    `pc:num`; `tables:num`; `stackpointer:int64`;
    `read (memory :> bytes64(read RSP s)) s`];;

(* ========================================================================= *)
(* The main loop.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The digit bytes as loaded by movzx esi,[base+rbp]; test esi,esi and then  *)
(* sign-extended by xor esi,0x80; sub rsi,0x80.                              *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_READ_WNAF_BYTE_1 = prove
 (`!a w k n j s.
        read (memory :> bytes(a,n)) s = p256_wnaf_bytes w k n /\ j < n
        ==> read (memory :> bytes8 (word_add a (word (1 * j)))) s =
            word_zx(iword(p256_wnaf_digit w k j):int64)`,
  REWRITE_TAC[MULT_CLAUSES; P256_DMUL_READ_WNAF_BYTE]);;

let P256_DMUL_DIGIT_LOAD = prove
 (`!d. abs d < &128
       ==> (val(word_zx(word_zx(word_zx(word_zx(iword d:int64):byte):int32)
                :int64):int32) = 0 <=> d = &0) /\
           word_sub (word_zx (word_xor (word_zx (word_zx (word_zx (word_zx
                      (iword d:int64):byte):int32):int64):int32) (word 128))
                     :int64) (word 128) = iword d`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_zx(iword d:int64):byte = iword d` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; WORD_IWORD; IWORD_EQ; DIMINDEX_8] THEN
    MP_TAC(ISPEC `d:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(m:int) divides n ==> (a == b) (mod n) ==> (a == b) (mod m)`) THEN
    REWRITE_TAC[GSYM(NUM_REDUCE_CONV `8 + 56`); INT_POW_ADD] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(iword d:byte) = d` MP_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`iword d:byte`,`b:byte`) THEN GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IVAL_EQ_0; GSYM VAL_EQ_0] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
    MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    SIMP_TAC[MOD_LT;
             ARITH_RULE `n < 2 EXP 8 ==> n < 2 EXP 32 /\ n < 2 EXP 64`];
    TRANS_TAC EQ_TRANS `word_sx(b:byte):int64` THEN CONJ_TAC THENL
     [CONV_TAC WORD_BLAST;
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[word_sx]]]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the loop body.                                                *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_ABBREV_ACC_TAC n names =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:x86state`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 4)) s`)))
   names [352;384;416]);;

(* At state s_n the next instruction is the movzx loading digit i of the
   digit array at a (w,k): simulate it, the test and the conditional jump,
   with the jump condition expressed as p256_wnaf_digit w k i = &0. *)

let P256_DMUL_DIGIT_LOAD_TAC w k a n =
  let s j = mk_var("s"^string_of_int j,`:x86state`) in
  let bth = prove(vsubst [w,`w:num`; k,`k:num`]
                    `abs(p256_wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC P256_DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL [a; w; k; `257`; `i:num`; s n] P256_DMUL_READ_WNAF_BYTE_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC [n+1;n+2] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[CONJUNCT1(MATCH_MP P256_DMUL_DIGIT_LOAD bth)] o
    check (can (term_match [] (vsubst [s(n+2),`s:x86state`]
                                 `read ZF s <=> a`)) o concl)) THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC [n+3];;

(* For a nonzero digit, the sign extension in the next two instructions. *)

let P256_DMUL_DIGIT_EXTEND_TAC w k n =
  let s = mk_var("s"^string_of_int (n+2),`:x86state`) in
  let bth = prove(vsubst [w,`w:num`; k,`k:num`]
                    `abs(p256_wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC P256_DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  X86_STEPS_TAC P256_DMUL_FB_EXEC [n+1;n+2] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[CONJUNCT2(MATCH_MP P256_DMUL_DIGIT_LOAD bth)] o
    check (can (term_match [] (vsubst [s,`s:x86state`] `read RSI s = a`)) o
           concl));;

let P256_DMUL_LOOP_GHOST_TAC =
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [bignum_triple_from_memory] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV NUM_MULT_CONV))) THEN
  CONV_TAC(RATOR_CONV(LAND_CONV
   (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
  GHOST_INTRO_TAC `atv:num`
   `read (memory :> bytes(word_add stackpointer (word 1440),512))` THEN
  GHOST_INTRO_TAC `Xa:num`
   `bignum_from_memory (word_add stackpointer (word 352),4)` THEN
  GHOST_INTRO_TAC `Ya:num`
   `bignum_from_memory (word_add stackpointer (word 384),4)` THEN
  GHOST_INTRO_TAC `Za:num`
   `bignum_from_memory (word_add stackpointer (word 416),4)` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

let P256_DMUL_GPART_TAC n =
  let s k = mk_var("s"^string_of_int k,`:x86state`) in
  P256_DMUL_DIGIT_LOAD_TAC `8` `m:num`
    `word_add stackpointer (word 2641):int64` n THEN
  ASM_CASES_TAC `p256_wnaf_digit 8 m i = &0` THENL
   [P256_RIP_REWRITE_TAC (n+3) [ASSUME `p256_wnaf_digit 8 m i = &0`] THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC [n+4] THEN
    P256_DMUL_LOOP_FINAL_TAC THEN P256_DMUL_BODY_MATH_TAC;
    P256_RIP_REWRITE_TAC (n+3) [ASSUME `~(p256_wnaf_digit 8 m i = &0)`] THEN
    MP_TAC(SPECL [`8`; `m:num`; `i:num`] P256_DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    P256_DMUL_DIGIT_EXTEND_TAC `8` `m:num` (n+3) THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC
     [n+6;n+7] THEN
    MP_TAC(SPECL [`word tables:int64`; `4096`; `gtv:num`; `idx2:num`;
                  s(n+7)] P256_DMUL_READ_TABLE_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [UNDISCH_TAC `idx2 < 64` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    LOCAL_ADDCHK_TAC `p256_wnaf_digit 8 m i` `idx2:num`
      `(gtv DIV 2 EXP (512 * idx2)) MOD 2 EXP 256`
      `(gtv DIV 2 EXP (512 * idx2 + 256)) MOD 2 EXP 256` (n+8) THEN
    P256_DMUL_ABBREV_ACC_TAC (n+8) ["X4a";"Y4a";"Z4a"] THEN
    P256_DMUL_FOLD_ADD_TAC P256_DMUL_MONT_INV_ADDG
     [ASSUME `idx2 < 64`;
      ASSUME `p256_wnaf_digit 8 m i = &(2 * idx2 + 1) \/
              p256_wnaf_digit 8 m i = --(&(2 * idx2 + 1))`;
      ASSUME `p256_dmul_mont_tabok G_256 64 gtv`] THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC [n+9] THEN
    P256_DMUL_LOOP_FINAL_TAC THEN P256_DMUL_BODY_MATH_TAC];;

let P256_DMUL_QPART_NONZERO_TAC =
  P256_RIP_REWRITE_TAC 7 [ASSUME `~(p256_wnaf_digit 5 nq i = &0)`] THEN
  MP_TAC(SPECL [`5`; `nq:num`; `i:num`] P256_DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx1:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `idx1 < 64` ASSUME_TAC THENL
   [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  P256_DMUL_DIGIT_EXTEND_TAC `5` `nq:num` 7 THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC (10--11) THEN
  MP_TAC(SPECL [`word_add stackpointer (word 1440):int64`; `512`; `atv:num`;
                `idx1:num`; `s11:x86state`] P256_DMUL_READ_TABLE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  LOCAL_ADDCHK_TAC `p256_wnaf_digit 5 nq i` `idx1:num`
    `(atv DIV 2 EXP (512 * idx1)) MOD 2 EXP 256`
    `(atv DIV 2 EXP (512 * idx1 + 256)) MOD 2 EXP 256` 12 THEN
  P256_DMUL_ABBREV_ACC_TAC 12 ["X3a";"Y3a";"Z3a"] THEN
  P256_DMUL_FOLD_ADD_TAC P256_DMUL_MONT_INV_ADDQ
   [ASSUME `idx1 < 8`;
    ASSUME `p256_wnaf_digit 5 nq i = &(2 * idx1 + 1) \/
            p256_wnaf_digit 5 nq i = --(&(2 * idx1 + 1))`];;

(* ------------------------------------------------------------------------- *)
(* The main loop: 257 iterations of double, then add the P and G digits.     *)
(* The digit position j is in RBP; at the loop end sub rbp,1 sets CF iff     *)
(* j was 0, and jae loops back otherwise.                                    *)
(* ------------------------------------------------------------------------- *)

let p256_dmul_loopinv = `\i s.
  (read RSP s = word_add stackpointer (word 352) /\
   read RBX s = word tables /\
   read RBP s = word_sub (word i) (word 1) /\
   read R13 s = word_add stackpointer (word 2384) /\
   read R14 s = word_add stackpointer (word 2641) /\
   read (memory :> bytes(word tables,4096)) s = gtv /\
   read (memory :> bytes(word_add stackpointer (word 2384),257)) s =
     p256_wnaf_bytes 5 nq 257 /\
   read (memory :> bytes(word_add stackpointer (word 2641),257)) s =
     p256_wnaf_bytes 8 m 257 /\
   !Q. R Q
       ==> Q IN group_carrier p256_group /\
           p256_dmul_mont_tabok Q 8
            (read (memory :>
                   bytes(word_add stackpointer (word 1440),512)) s) /\
           represents_p256
            (group_mul p256_group
               (group_zpow p256_group Q (p256_wnaf_top 5 nq i))
               (group_zpow p256_group G_256 (p256_wnaf_top 8 m i)))
            (bignum_triple_from_memory
               (word_add stackpointer (word 352),4) s)) /\
  (read CF s <=> i = 0)`;;

let P256_DMUL_MAINLOOP_CORRECT = prove
 (`!(R:(int#int)option->bool) nq m gtv tables pc stackpointer.
     nonoverlapping (stackpointer,2912) (word pc,0x4936) /\
     nonoverlapping (stackpointer,2912) (word tables,4096) /\
     nq < 2 EXP 256 /\ m < 2 EXP 256 /\ p256_dmul_mont_tabok G_256 64 gtv
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
               read RIP s = word(pc + 0x8f7) /\
               read RSP s = word_add stackpointer (word 352) /\
               read RBX s = word tables /\
               read RBP s = word 256 /\
               read R13 s = word_add stackpointer (word 2384) /\
               read R14 s = word_add stackpointer (word 2641) /\
               read (memory :> bytes(word tables,4096)) s = gtv /\
               read (memory :>
                     bytes(word_add stackpointer (word 2384),257)) s =
                 p256_wnaf_bytes 5 nq 257 /\
               read (memory :>
                     bytes(word_add stackpointer (word 2641),257)) s =
                 p256_wnaf_bytes 8 m 257 /\
               read (memory :> bytes(word_add stackpointer (word 352),96)) s =
                 0 /\
               !Q. R Q
                   ==> Q IN group_carrier p256_group /\
                       p256_dmul_mont_tabok Q 8
                        (read (memory :> bytes
                           (word_add stackpointer (word 1440),512)) s))
          (\s. read RIP s = word(pc + 0x94c) /\
               !Q. R Q
                   ==> represents_p256
                        (group_mul p256_group (group_pow p256_group Q nq)
                                              (group_pow p256_group G_256 m))
                        (bignum_triple_from_memory
                           (word_add stackpointer (word 352),4) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBP] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,2912)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_WHILE_PDOWN_TAC `257` `pc + 0x8f7` `pc + 0x94a`
    p256_dmul_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[P256_WNAF_TOP_257; GROUP_ZPOW_0] THEN
    CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; P256_DMUL_MONT_REPRESENTS_ZERO];

    (*** Loop body: double, then the P digit, then the G digit ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    VAL_INT64_TAC `i:num` THEN
    P256_DMUL_LOOP_GHOST_TAC THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC (1--3) THEN
    LOCAL_JDOUBLE_TAC 4 THEN
    P256_DMUL_ABBREV_ACC_TAC 4 ["X2a";"Y2a";"Z2a"] THEN
    P256_DMUL_FOLD_DOUBLE_TAC P256_DMUL_MONT_INV_DOUBLE THEN
    P256_DMUL_DIGIT_LOAD_TAC `5` `nq:num`
      `word_add stackpointer (word 2384):int64` 4 THEN
    ASM_CASES_TAC `p256_wnaf_digit 5 nq i = &0` THENL
     [P256_RIP_REWRITE_TAC 7 [ASSUME `p256_wnaf_digit 5 nq i = &0`] THEN
      P256_DMUL_GPART_TAC 7;
      P256_DMUL_QPART_NONZERO_TAC THEN P256_DMUL_GPART_TAC 12];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN P256_DMUL_LOOP_GHOST_TAC THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC [1] THEN
    P256_DMUL_LOOP_FINAL_TAC;

    (*** Exit ***)

    P256_DMUL_LOOP_GHOST_TAC THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC [1] THEN
    P256_DMUL_LOOP_FINAL_TAC THEN
    X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
    ASM_SIMP_TAC[P256_WNAF_TOP_0; ARITH; GROUP_ZPOW_POW]]);;

(* ========================================================================= *)
(* The construction of the table of odd multiples 1, 3, ..., 15 of the       *)
(* point, its batch inversion and its conversion to affine form, from pc +   *)
(* 0x1c7 to pc + 0x8a5.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The symbolic simulation of the table construction.                        *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_ABBREV_READS_TAC n names offs =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:x86state`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 4)) s`)))
   names offs);;

let p256_dmul_ptable_montmuls =
  let blk k =
    let sk = string_of_int k and sk1 = string_of_int (k-1) in
    [("iz"^sk,2208); ("ip"^sk1,2176); ("iza"^sk,2240); ("izb"^sk,2272);
     ("ax"^sk,1440 + 64 * k); ("ay"^sk,1472 + 64 * k)] in
  List.concat (map blk [7;6;5;4;3;2;1]) @
  [("iza0",2240); ("izb0",2272); ("ax0",1440); ("ay0",1472)];;

let P256_DMUL_PTABLE_SIM_TAC =
  let EXEC = P256_DMUL_FB_EXEC in
  X86_STEPS_TAC EXEC (1--3) THEN LOCAL_JDOUBLE_TAC 4 THEN
  P256_DMUL_ABBREV_READS_TAC 4 ["dqx";"dqy";"dqz"] [448;480;512] THEN
  EVERY (map (fun k ->
    let sk = string_of_int k in
    X86_STEPS_TAC EXEC ((5*k)--(5*k+3)) THEN LOCAL_JADD_TAC (5*k+4) THEN
    P256_DMUL_ABBREV_READS_TAC (5*k+4) ["jx"^sk;"jy"^sk;"jz"^sk]
      [672+96*k;704+96*k;736+96*k]) (1--7)) THEN
  EVERY (map (fun j ->
    X86_STEPS_TAC EXEC ((40+5*j)--(43+5*j)) THEN
    LOCAL_MONTMUL_TAC (44+5*j) THEN
    P256_DMUL_ABBREV_READS_TAC (44+5*j) ["pz"^string_of_int j] [1952+32*j])
   (0--6)) THEN
  X86_STEPS_TAC EXEC (75--77) THEN LOCAL_MONTINV_TAC 78 THEN
  P256_DMUL_ABBREV_READS_TAC 78 ["ip7"] [2176] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `ip7:num`)) THEN
  EVERY (map2 (fun i (nm,off) ->
    X86_STEPS_TAC EXEC ((79+5*i)--(82+5*i)) THEN
    LOCAL_MONTMUL_TAC (83+5*i) THEN
    P256_DMUL_ABBREV_READS_TAC (83+5*i) [nm] [off])
   (0--45) p256_dmul_ptable_montmuls);;

let P256_DMUL_PTABLE_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:(int#int)option` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[ARITH_RULE `64 * 8 = 512`]
   (SPECL [`word_add stackpointer (word 1440):int64`; `8`]
     P256_DMUL_MONT_TABOK_MEMORY)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> exists (fun v -> type_of v = `:x86state`) (frees(concl th)));;

(* ------------------------------------------------------------------------- *)
(* The table construction segment.                                           *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_PTABLE_CORRECT = time prove
 (`!x y z pc tables stackpointer.
     nonoverlapping (stackpointer,2912) (word pc,0x4936)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
               read RIP s = word(pc + 0x1c7) /\
               read RSP s = word_add stackpointer (word 352) /\
               bignum_triple_from_memory
                 (word_add stackpointer (word 672),4) s = (x,y,z))
          (\s. read RIP s = word(pc + 0x8a5) /\
               !Q. Q IN group_carrier p256_group /\
                   ~(Q = group_id p256_group) /\
                   represents_p256 Q (x,y,z)
                   ==> p256_dmul_mont_tabok Q 8
                        (read (memory :> bytes
                           (word_add stackpointer (word 1440),512)) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,2304)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  P256_DMUL_PTABLE_SIM_TAC THEN P256_DMUL_PTABLE_FINAL_TAC THEN
  P256_DMUL_MONT_PTABLE_MATH_TAC);;

(* ========================================================================= *)
(* The main correctness theorem, from pc + 0x11 (after the register saves    *)
(* and stack allocation) to pc + 0x9c2.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The G table and other small lemmas.                                       *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_BYTES_LOADED_DATA =
  P256_DMUL_BYTES_LOADED_RULE
    p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data;;

let P256_DMUL_GTABLE_THM =
  P256_DMUL_GTABLE_RULE p256_dmul_mont_representation
    p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data;;

let P256_DMUL_GTABLE_TABOK =
  P256_DMUL_GTABLE_TABOK_RULE p256_dmul_mont_representation
    P256_DMUL_GTABLE_THM;;

let P256_DMUL_GTABLE_ENTRY0 =
  P256_DMUL_GTABLE_ENTRY0_RULE p256_dmul_mont_representation
    P256_DMUL_GTABLE_THM;;

(* When the z coordinate of the input is 0, so is the OR of its words left
   in rax and used by the conditional moves. *)

let P256_DMUL_OR4_ZERO = prove
 (`!a b c d:int64.
     bignum_of_wordlist [a;b;c;d] = 0
     ==> word_or (word_or (word_or a b) c) d = word 0`,
  REWRITE_TAC[GSYM P256_DMUL_OR4_EQ_0; VAL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the segments.                                                 *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_PTABLE_CORRECT' =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ]
         P256_DMUL_PTABLE_CORRECT)));;

let P256_DMUL_ACC_ADDR_FIX = CONJ
  (WORD_RULE `word_add (word_add stackpointer (word 352))
                       (word(8 * 4)):int64 =
              word_add stackpointer (word 384)`)
  (WORD_RULE `word_add (word_add stackpointer (word 352))
                       (word(16 * 4)):int64 =
              word_add stackpointer (word 416)`);;

(* After the main loop (state s_n): copy the accumulator to the output. *)

let P256_DMUL_OUTPUT_TAC n =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[P256_DMUL_ACC_ADDR_FIX] o
    check (fun th -> is_forall(concl th) && free_in s (concl th))) THEN
  ABBREV_TAC(vsubst [s,`s:x86state`]
   `rx = read (memory :>
               bytes(word_add stackpointer (word 352),8 * 4)) s`) THEN
  ABBREV_TAC(vsubst [s,`s:x86state`]
   `ry = read (memory :>
               bytes(word_add stackpointer (word 384),8 * 4)) s`) THEN
  ABBREV_TAC(vsubst [s,`s:x86state`]
   `rz = read (memory :>
               bytes(word_add stackpointer (word 416),8 * 4)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "rx_" (vsubst [s,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word 352),8 * 4)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "ry_" (vsubst [s,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word 384),8 * 4)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "rz_" (vsubst [s,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word 416),8 * 4)) s`) THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC
   ((n+1)--(n+24)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* The rest of the proof after the test of the z coordinate of the point
   (state s17), in the two cases. If z = 0 (zcase = true) the code uses the
   generator G_256 in place of the point, from the first G table entry with
   z coordinate 2^256 mod p_256 (Montgomery 1), and scalar 0. *)

let P256_DMUL_MAIN_BRANCH_TAC zcase =
  let EXEC = P256_DMUL_FB_EXEC in
  let nq = if zcase then `0` else `n:num` in
  let jx,jy,jz =
    if zcase then `gx:num`,`gy:num`,`2 EXP 256 MOD p_256`
    else `x:num`,`y:num`,`z:num` in
  let rd off = vsubst [mk_small_numeral off,`off:num`]
    `read (memory :> bytes(word_add stackpointer (word off),8 * 4)) s79` in
  let rtm =
    if zcase then `\Q:(int#int)option. Q = G_256`
    else `\Q:(int#int)option.
             Q IN group_carrier p256_group /\ represents_p256 Q (x,y,z)` in
  let rlemma,rhyp =
    if zcase then P256_DMUL_MONT_R_ZERO,`represents2_p256 G_256 (gx,gy)`
    else P256_DMUL_MONT_R_NONZERO,`~(z = 0)` in
  (if zcase then
     FIRST_X_ASSUM(ASSUME_TAC o
       REWRITE_RULE[MATCH_MP P256_DMUL_OR4_ZERO
         (TRANS (ASSUME `bignum_of_wordlist [z_0; z_1; z_2; z_3] = z`)
                (ASSUME `z = 0`))] o
       check (can (term_match [] `read RAX s17 = a`) o concl))
   else ALL_TAC) THEN
  X86_STEPS_TAC EXEC (18--73) THEN
  SUBGOAL_THEN
   (vsubst [nq,`k:num`]
     `read (memory :> bytes(word_add stackpointer (word 2304),8 * 5)) s73 =
      k`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  LOCAL_RECODE_TAC `5` nq 74 THEN
  X86_STEPS_TAC EXEC (75--78) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 2344),8 * 5)) s78 = m`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0];
    ALL_TAC] THEN
  LOCAL_RECODE_TAC `8` `m:num` 79 THEN
  SUBGOAL_THEN
   (list_mk_conj [mk_eq(rd 672,jx); mk_eq(rd 704,jy); mk_eq(rd 736,jz)])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_MONT_ONE];
    ALL_TAC] THEN
  P256_DMUL_LOCAL_SIM_TAC (EXEC,P256_DMUL_PTABLE_CORRECT')
   [jx; jy; jz; `pc:num`; `tables:num`; `stackpointer:int64`] 80 THEN
  ABBREV_TAC
   `atv =
    read (memory :> bytes(word_add stackpointer (word 1440),512)) s80` THEN
  X86_STEPS_TAC EXEC (81--96) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 352),96)) s96 = 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `96 = 8 * 12`] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
      ASSUME_TAC(MATCH_MP rlemma (CONJ (ASSUME rhyp) th))) o
    check (fun th -> is_forall(concl th) && free_in `atv:num` (concl th))) THEN
  P256_DMUL_LOCAL_SIM_TAC (EXEC,P256_DMUL_MAINLOOP_CORRECT)
   [rtm; nq; `m:num`;
    `num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data`;
    `tables:num`; `pc:num`; `stackpointer:int64`] 97 THEN
  P256_DMUL_OUTPUT_TAC 97 THEN
  (if zcase then
     MATCH_MP_TAC P256_DMUL_MONT_FINAL_ZERO THEN CONJ_TAC THENL
      [REFL_TAC;
       FIRST_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
         is_forall(concl th) && free_in `rx:num` (concl th)))]
   else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main correctness theorem.                                             *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_FB_CORRECT = time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer.
     riprel32_within_bounds tables (pc + 0x1b) /\
     ALL (nonoverlapping (stackpointer,2912))
         [(word pc,0x4936); (word tables,4096); (res,96); (scalar,32);
          (point,96); (bscalar,32)] /\
     nonoverlapping (res,96) (word pc,0x4936)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
               read RIP s = word(pc + 0x11) /\
               bytes_loaded s (word tables)
                 p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data /\
               read RSP s = word_add stackpointer (word 352) /\
               C_ARGUMENTS [res; scalar; point; bscalar] s /\
               bignum_from_memory (scalar,4) s = n /\
               bignum_triple_from_memory (point,4) s = xyz /\
               bignum_from_memory (bscalar,4) s = m)
          (\s. read RIP s = word(pc + 0x9c2) /\
               !P. P IN group_carrier p256_group /\ represents_p256 P xyz
                   ==> represents_p256
                        (group_mul p256_group (group_pow p256_group P n)
                                              (group_pow p256_group G_256 m))
                        (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(stackpointer,2912)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `n:num`; `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; P256_DMUL_BYTES_LOADED_DATA] THEN
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN BIGNUM_TERMRANGE_TAC `4` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 256 /\ m < 2 EXP 256` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `256 = 64 * 4`]; ALL_TAC] THEN
  REWRITE_TAC[bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** The G table facts and digitization of the inputs ***)

  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P256_DMUL_GTABLE_TABOK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P256_DMUL_GTABLE_ENTRY0) THEN
  ABBREV_TAC `gx = read (memory :> bytes(word tables,8 * 4)) s0` THEN
  ABBREV_TAC
   `gy = read (memory :> bytes(word_add (word tables) (word 32),8 * 4))
         s0` THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(point,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes(word_add point (word 32),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 64),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word tables,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 32),8 * 4)) s0` THEN

  (*** The setup up to the test of the z coordinate ***)

  X86_STEPS_TAC P256_DMUL_FB_EXEC (1--2) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read RBX s2 = a`) o concl)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC (3--17) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read ZF s17 <=> a`) o concl)) THEN
  REWRITE_TAC[P256_DMUL_OR4_EQ_0; ASSUME
   `bignum_of_wordlist [z_0; z_1; z_2; z_3] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] `read ZF s17 <=> a`) o concl)) THEN
    ASSUME_TAC th) THENL
   [P256_DMUL_MAIN_BRANCH_TAC true; P256_DMUL_MAIN_BRANCH_TAC false]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the standard ABI version.                                  *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_FB_STANDARD_CORRECT =
 time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x1b) /\
    ALL (nonoverlapping (word_sub stackpointer (word 2960),2960))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables));
         (word tables,4096); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables));
         (word_sub stackpointer (word 2960),2968)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,4) s = n /\
              bignum_triple_from_memory (point,4) s = xyz /\
              bignum_from_memory (bscalar,4) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p256_group /\ represents_p256 P xyz
                  ==> represents_p256
                       (group_mul p256_group (group_pow p256_group P n)
                                             (group_pow p256_group G_256 m))
                       (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 2960),2960)])`,
  REWRITE_TAC[P256_DMUL_BYTES_LOADED_DATA;
              fst P256_DMUL_FB_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P256_DMUL_FB_EXEC
   (REWRITE_RULE[P256_DMUL_BYTES_LOADED_DATA;
                 fst P256_DMUL_FB_EXEC]
    P256_DMUL_FB_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 2960);;

(* ========================================================================= *)
(* Memory safety. The function is not constant-time, so as for the           *)
(* VARIABLE_TIME rejection sampling functions only memory safety is proved,  *)
(* with postconditions exists e2. read events s = APPEND e2 e /\             *)
(* memaccess_inbounds e2 R W, and the callee theorems are used in that form. *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The field operations and the local point operations.                      *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_MONTINV_MS = P256_DMUL_MEMSAFE_OF_SAFE
  (X86_SIMD_SHARPEN_RULE BIGNUM_MONTINV_P256_NOIBT_SUBROUTINE_SAFE
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montinv_p256_tmc
       BIGNUM_MONTINV_P256_SAFE `[RBX; RBP; R12; R13; R14; R15]` 288 THEN
     DISCHARGE_SAFETY_PROPERTY_TAC));;

let P256_DMUL_MONTMUL_MS = P256_DMUL_MEMSAFE_OF_SAFE
  (X86_SIMD_SHARPEN_RULE BIGNUM_MONTMUL_P256_NOIBT_SUBROUTINE_SAFE
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montmul_p256_tmc
       BIGNUM_MONTMUL_P256_SAFE `[RBX; R12; R13; R14; R15]` 40 THEN
     DISCHARGE_SAFETY_PROPERTY_TAC));;

let P256_DMUL_MONTSQR_MS = P256_DMUL_MEMSAFE_OF_SAFE
  (X86_SIMD_SHARPEN_RULE BIGNUM_MONTSQR_P256_NOIBT_SUBROUTINE_SAFE
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montsqr_p256_tmc
       BIGNUM_MONTSQR_P256_SAFE `[RBX; RBP; R12; R13; R14; R15]` 48 THEN
     DISCHARGE_SAFETY_PROPERTY_TAC));;

let P256_DMUL_JDOUBLE_MS = P256_DMUL_MEMSAFE_OF_SAFE
  (X86_SIMD_SHARPEN_RULE P256_MONTJDOUBLE_NOIBT_SUBROUTINE_SAFE
    (X86_PROMOTE_RETURN_STACK_TAC p256_montjdouble_tmc
       P256_MONTJDOUBLE_SAFE `[RBX; RBP; R12; R13; R14; R15]` 240 THEN
     DISCHARGE_SAFETY_PROPERTY_TAC));;

let P256_DMCM_MS_CALLS =
  [0x387a,bignum_montmul_p256_tmc,
   [`read RDI s`; `read RSI s`; `read RDX s`],P256_DMUL_MONTMUL_MS;
   0x3abc,bignum_montsqr_p256_tmc,
   [`read RDI s`; `read RSI s`],P256_DMUL_MONTSQR_MS];;

let P256_DMUL_LOCAL_MONTJADD_MEMSAFE = time prove
 (`!e p3 p1 p2 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 344),344))
        [word pc,
         LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc;
         p1,96; p2,96] /\
        ALL (nonoverlapping (p3,96))
        [word pc,
         LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc;
         word_sub stackpointer (word 344),352]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [p3; p1; p2] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      memaccess_inbounds e2
                      [p1,96; p2,96; p3,96;
                       word_sub stackpointer (word 344),352]
                      [p3,96; word_sub stackpointer (word 344),344]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE [RIP] ,,
             MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
             MAYCHANGE
             [memory :> bytes (p3,96);
              memory :> bytes (word_sub stackpointer (word 344),344)])`,
  P256_DMC_MS_ROUTINE_TAC p256_dmcm_r P256_DMCM_MS_CALLS 344);;

let P256_DMUL_LOCAL_MONTJMIXADD_MEMSAFE = time prove
 (`!e p3 p1 p2 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 312),312))
        [word pc,
         LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc;
         p1,96; p2,64] /\
        ALL (nonoverlapping (p3,96))
        [word pc,
         LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc;
         word_sub stackpointer (word 312),320]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   p256_montjscalarmuldouble_VARIABLE_TIME_fb_routines_mc /\
                 read RIP s = word(pc + 0x1ced) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [p3; p1; p2] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      memaccess_inbounds e2
                      [p1,96; p2,64; p3,96;
                       word_sub stackpointer (word 312),320]
                      [p3,96; word_sub stackpointer (word 312),312]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE [RIP] ,,
             MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
             MAYCHANGE
             [memory :> bytes (p3,96);
              memory :> bytes (word_sub stackpointer (word 312),312)])`,
  P256_DMC_MS_ROUTINE_TAC p256_dmcm_r P256_DMCM_MS_CALLS 312);;

(* ------------------------------------------------------------------------- *)
(* Simulation of the local subroutines, instantiating the initial trace of   *)
(* the subroutine theorem with the current one.                              *)
(* ------------------------------------------------------------------------- *)

let LOCAL_JADD_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0xc64,p256_dmcm_r.p256_dmc_mc,P256_DMUL_LOCAL_MONTJADD_MEMSAFE)
  [`read events s`; `read RDI s`; `read RSI s`; `read RDX s`;
   `pc + 0xc64`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_JDOUBLE_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0x1300,p256_montjdouble_tmc,P256_DMUL_JDOUBLE_MS)
  [`read events s`; `read RDI s`; `read RSI s`;
   `pc + 0x1300`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_JMIXADD_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0xc64,p256_dmcm_r.p256_dmc_mc,P256_DMUL_LOCAL_MONTJMIXADD_MEMSAFE)
  [`read events s`; `read RDI s`; `read RSI s`; `read RDX s`;
   `pc + 0xc64`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_MONTINV_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0x2ecd,bignum_montinv_p256_tmc,P256_DMUL_MONTINV_MS)
  [`read events s`; `read RDI s`; `read RSI s`;
   `pc + 0x2ecd`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_MONTMUL_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P256_DMUL_FB_EXEC,
    0x44de,bignum_montmul_p256_tmc,P256_DMUL_MONTMUL_MS)
  [`read events s`; `read RDI s`; `read RSI s`; `read RDX s`;
   `pc + 0x44de`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* The local subroutine theorems stated directly here are instantiated
   with `read events s`, whose addresses must first be normalized in the
   same way as those of the instantiated precondition. *)

let P256_DMUL_NORMALIZE_EVENTS_TAC n =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read events s = e` in
  FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) o
    check (can (term_match [] pat) o concl));;

let P256_DMUL_LOCAL_MS_SIM_TAC (execth,subth) ilist0 n =
  P256_DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN
  P256_DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n;;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the local checked mixed addition subroutine. The table   *)
(* index is |d| >> 1 without any masking, so this uses the oddness and bound *)
(* of the digit d.                                                           *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_LOCAL_ADDCHK_MEMSAFE = prove
 (`!tab d idx pc tables stackpointer returnaddress e.
        idx < 64 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,672) (word pc,0x4936) /\
        nonoverlapping (stackpointer,672) (word_add tab (word(64 * idx)),64)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                 (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
                  read RIP s = word(pc + 0xa46) /\
                  read RSP s = word_add stackpointer (word 344) /\
                  read (memory :>
                        bytes64(word_add stackpointer (word 344))) s =
                  returnaddress /\
                  read RDI s = tab /\ read RSI s = iword d /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 352) /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2
                      [word_add tab (word(64 * idx)),64; stackpointer,672]
                      [stackpointer,672])
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI;
                         R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(stackpointer,672)])`,
  P256_DMC_ADDCHK_MEMSAFE_TAC
   P256_DMUL_FB_EXEC 344
   (LOCAL_JMIXADD_MS_TAC,LOCAL_MONTMUL_MS_TAC,LOCAL_JDOUBLE_MS_TAC));;

let LOCAL_ADDCHK_MS_TAC dtm idxtm =
  P256_DMUL_LOCAL_MS_SIM_TAC
   (P256_DMUL_FB_EXEC,
    P256_DMUL_LOCAL_ADDCHK_MEMSAFE)
   [`read RDI s`; dtm; idxtm; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read (memory :> bytes64(read RSP s)) s`; `read events s`];;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the table construction segment.                          *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_PTABLE_MS_SIM_TAC =
  let EXEC = P256_DMUL_FB_EXEC in
  X86_STEPS_TAC EXEC (1--3) THEN LOCAL_JDOUBLE_MS_TAC 4 THEN
  EVERY (map (fun k ->
    X86_STEPS_TAC EXEC ((5*k)--(5*k+3)) THEN LOCAL_JADD_MS_TAC (5*k+4))
   (1--7)) THEN
  EVERY (map (fun j ->
    X86_STEPS_TAC EXEC ((40+5*j)--(43+5*j)) THEN LOCAL_MONTMUL_MS_TAC (44+5*j))
   (0--6)) THEN
  X86_STEPS_TAC EXEC (75--77) THEN LOCAL_MONTINV_MS_TAC 78 THEN
  EVERY (map (fun i ->
    X86_STEPS_TAC EXEC ((79+5*i)--(82+5*i)) THEN LOCAL_MONTMUL_MS_TAC (83+5*i))
   (0--45));;

let P256_DMUL_PTABLE_MEMSAFE = time prove
 (`!pc tables stackpointer e.
     nonoverlapping (stackpointer,2912) (word pc,0x4936)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
               read RIP s = word(pc + 0x1c7) /\
               read RSP s = word_add stackpointer (word 352) /\
               read events s = e)
          (\s. read RIP s = word(pc + 0x8a5) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [stackpointer,2304] [stackpointer,2304])
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,2304)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  P256_DMUL_PTABLE_MS_SIM_TAC THEN P256_DMUL_MS_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the main loop. The digit bytes are known from the        *)
(* recoding, which bounds the table indices.                                 *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_MS_GPART_TAC n =
  let EXEC = P256_DMUL_FB_EXEC in
  P256_DMUL_DIGIT_LOAD_TAC `8` `m:num`
    `word_add stackpointer (word 2641):int64` n THEN
  ASM_CASES_TAC `p256_wnaf_digit 8 m i = &0` THENL
   [P256_RIP_REWRITE_TAC (n+3) [ASSUME `p256_wnaf_digit 8 m i = &0`] THEN
    X86_STEPS_TAC EXEC [n+4] THEN P256_DMUL_MS_LOOP_FINAL_TAC;
    P256_RIP_REWRITE_TAC (n+3) [ASSUME `~(p256_wnaf_digit 8 m i = &0)`] THEN
    MP_TAC(SPECL [`8`; `m:num`; `i:num`] P256_DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    P256_DMUL_DIGIT_EXTEND_TAC `8` `m:num` (n+3) THEN
    X86_STEPS_TAC EXEC [n+6;n+7] THEN
    LOCAL_ADDCHK_MS_TAC `p256_wnaf_digit 8 m i` `idx2:num` (n+8) THEN
    X86_STEPS_TAC EXEC [n+9] THEN P256_DMUL_MS_LOOP_FINAL_TAC];;

let P256_DMUL_MS_QPART_TAC =
  P256_RIP_REWRITE_TAC 7 [ASSUME `~(p256_wnaf_digit 5 nq i = &0)`] THEN
  MP_TAC(SPECL [`5`; `nq:num`; `i:num`] P256_DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx1:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `idx1 < 64` ASSUME_TAC THENL
   [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  P256_DMUL_DIGIT_EXTEND_TAC `5` `nq:num` 7 THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC (10--11) THEN
  LOCAL_ADDCHK_MS_TAC `p256_wnaf_digit 5 nq i` `idx1:num` 12;;

let p256_dmul_ms_loopinv = `\i s.
  (read RSP s = word_add stackpointer (word 352) /\
   read RBX s = word tables /\
   read RBP s = word_sub (word i) (word 1) /\
   read R13 s = word_add stackpointer (word 2384) /\
   read R14 s = word_add stackpointer (word 2641) /\
   read (memory :> bytes(word_add stackpointer (word 2384),257)) s =
     p256_wnaf_bytes 5 nq 257 /\
   read (memory :> bytes(word_add stackpointer (word 2641),257)) s =
     p256_wnaf_bytes 8 m 257 /\
   (exists ea. read events s = APPEND ea e /\
               memaccess_inbounds ea [word tables,4096; stackpointer,2912]
                                     [stackpointer,2912])) /\
  (read CF s <=> i = 0)`;;

let P256_DMUL_MAINLOOP_MEMSAFE = time prove
 (`!nq m pc tables stackpointer e.
     nonoverlapping (stackpointer,2912) (word pc,0x4936) /\
     nonoverlapping (stackpointer,2912) (word tables,4096)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
               read RIP s = word(pc + 0x8f7) /\
               read RSP s = word_add stackpointer (word 352) /\
               read RBX s = word tables /\
               read RBP s = word 256 /\
               read R13 s = word_add stackpointer (word 2384) /\
               read R14 s = word_add stackpointer (word 2641) /\
               read (memory :>
                     bytes(word_add stackpointer (word 2384),257)) s =
                 p256_wnaf_bytes 5 nq 257 /\
               read (memory :>
                     bytes(word_add stackpointer (word 2641),257)) s =
                 p256_wnaf_bytes 8 m 257 /\
               read events s = e)
          (\s. read RIP s = word(pc + 0x94c) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [word tables,4096; stackpointer,2912]
                                       [stackpointer,2912])
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBP] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,2912)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_WHILE_PDOWN_TAC `257` `pc + 0x8f7` `pc + 0x94a`
    p256_dmul_ms_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN P256_DMUL_MEMSAFE_CONJ_TAC THEN
    CONV_TAC WORD_REDUCE_CONV;

    (*** Loop body: double, then the P digit, then the G digit ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    VAL_INT64_TAC `i:num` THEN
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC (1--3) THEN
    LOCAL_JDOUBLE_MS_TAC 4 THEN
    P256_DMUL_DIGIT_LOAD_TAC `5` `nq:num`
      `word_add stackpointer (word 2384):int64` 4 THEN
    ASM_CASES_TAC `p256_wnaf_digit 5 nq i = &0` THENL
     [P256_RIP_REWRITE_TAC 7 [ASSUME `p256_wnaf_digit 5 nq i = &0`] THEN
      P256_DMUL_MS_GPART_TAC 7;
      P256_DMUL_MS_QPART_TAC THEN P256_DMUL_MS_GPART_TAC 12];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit ***)

    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC P256_DMUL_FB_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main memory safety theorem.                                           *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECODE_MS_TAC wtm ktm =
  let th =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P256_DMUL_LOCAL_RECODE_MEMSAFE in
  P256_DMUL_LOCAL_MS_SIM_TAC
   (P256_DMUL_FB_EXEC,th)
   [`read RDI s`; `read RSI s`; wtm; ktm; `pc:num`; `tables:num`;
    `read RSP s`; `read (memory :> bytes64(read RSP s)) s`;
    `read events s`];;

let P256_DMUL_MS_MAIN_BRANCH_TAC zcase =
  let EXEC = P256_DMUL_FB_EXEC in
  let nq = if zcase then `0` else `n:num` in
  (if zcase then
     FIRST_X_ASSUM(ASSUME_TAC o
       REWRITE_RULE[MATCH_MP P256_DMUL_OR4_ZERO
         (TRANS (ASSUME `bignum_of_wordlist [z_0; z_1; z_2; z_3] = z`)
                (ASSUME `z = 0`))] o
       check (can (term_match [] `read RAX s17 = a`) o concl))
   else ALL_TAC) THEN
  X86_STEPS_TAC EXEC (18--73) THEN
  SUBGOAL_THEN
   (vsubst [nq,`k:num`]
     `read (memory :> bytes(word_add stackpointer (word 2304),8 * 5)) s73 =
      k`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  LOCAL_RECODE_MS_TAC `5` nq 74 THEN
  X86_STEPS_TAC EXEC (75--78) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 2344),8 * 5)) s78 = m`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0];
    ALL_TAC] THEN
  LOCAL_RECODE_MS_TAC `8` `m:num` 79 THEN
  P256_DMUL_LOCAL_MS_SIM_TAC (EXEC,P256_DMUL_PTABLE_MEMSAFE)
   [`pc:num`; `tables:num`; `stackpointer:int64`; `read events s`] 80 THEN
  X86_STEPS_TAC EXEC (81--96) THEN
  P256_DMUL_LOCAL_MS_SIM_TAC (EXEC,P256_DMUL_MAINLOOP_MEMSAFE)
   [nq; `m:num`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 97 THEN
  X86_STEPS_TAC EXEC (98--121) THEN
  P256_DMUL_MS_FINAL_TAC;;

let P256_DMUL_FB_MEMSAFE = time prove
 (`!e res scalar point bscalar tables pc stackpointer.
     riprel32_within_bounds tables (pc + 0x1b) /\
     ALL (nonoverlapping (stackpointer,2912))
         [(word pc,0x4936); (word tables,4096); (res,96); (scalar,32);
          (point,96); (bscalar,32)] /\
     nonoverlapping (res,96) (word pc,0x4936)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
               read RIP s = word(pc + 0x11) /\
               bytes_loaded s (word tables)
                 p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data /\
               read RSP s = word_add stackpointer (word 352) /\
               C_ARGUMENTS [res; scalar; point; bscalar] s /\
               read events s = e)
          (\s. read RIP s = word(pc + 0x9c2) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [scalar,32; point,96; bscalar,32; res,96;
                    stackpointer,2912; word tables,4096]
                   [res,96; stackpointer,2912])
          (MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(stackpointer,2912)])`,
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; P256_DMUL_BYTES_LOADED_DATA] THEN
  GHOST_INTRO_TAC `n:num` `bignum_from_memory (scalar,4)` THEN
  GHOST_INTRO_TAC `m:num` `bignum_from_memory (bscalar,4)` THEN
  GHOST_INTRO_TAC `z:num`
   `bignum_from_memory (word_add point (word 64),4)` THEN
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN BIGNUM_TERMRANGE_TAC `4` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 256 /\ m < 2 EXP 256` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `256 = 64 * 4`]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 64),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 4)) s0` THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC (1--2) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read RBX s2 = a`) o concl)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC (3--17) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read ZF s17 <=> a`) o concl)) THEN
  REWRITE_TAC[P256_DMUL_OR4_EQ_0; ASSUME
   `bignum_of_wordlist [z_0; z_1; z_2; z_3] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] `read ZF s17 <=> a`) o concl)) THEN
    ASSUME_TAC th) THENL
   [P256_DMUL_MS_MAIN_BRANCH_TAC true; P256_DMUL_MS_MAIN_BRANCH_TAC false]);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the standard ABI version. As on ARM, the stack wrapper   *)
(* is simulated by hand, instantiating the core theorem with the trace       *)
(* after the register saves.                                                 *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_SPEC_EVENTS_TAC n th0 rest =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read events s = e:(uarch_event)list` in
  FIRST_ASSUM(fun th ->
    if can (term_match [s] pat) (concl th)
    then MP_TAC(SPECL (rand(concl th)::rest) th0)
    else NO_TAC);;

let P256_DMUL_CALLEE_SAVED_TAC =
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`];;

let P256_DMUL_NOIBT_SAFE_TAC =
  REWRITE_TAC[P256_DMUL_BYTES_LOADED_DATA;
              fst P256_DMUL_FB_EXEC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 2960 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  P256_DMUL_CALLEE_SAVED_TAC THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC (1--7) THEN
  P256_DMUL_SPEC_EVENTS_TAC 7
   (REWRITE_RULE[P256_DMUL_BYTES_LOADED_DATA]
      P256_DMUL_FB_MEMSAFE)
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `tables:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM ACCEPT_TAC) THEN
    NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  X86_BIGSTEP_TAC P256_DMUL_FB_EXEC "s8" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  X86_STEPS_TAC P256_DMUL_FB_EXEC (9--16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P256_DMUL_DISCHARGE_MEMSAFE_TAC;;

let P256_DMUL_FB_STANDARD_SAFE =
 time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x1b) /\
    ALL (nonoverlapping (word_sub stackpointer (word 2960),2960))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables));
         (word tables,4096); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables));
         (word_sub stackpointer (word 2960),2968)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,32; point,96; bscalar,32; res,96;
                   word_sub stackpointer (word 2960),2968; word tables,4096]
                  [res,96; word_sub stackpointer (word 2960),2960])
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 2960),2960)])`,
  P256_DMUL_NOIBT_SAFE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main code: the fallback, the frame, the recoding of the scalars,      *)
(* the digits, the calls of the routines of the copy of the local            *)
(* routines of p256_montjscalarmul, the table of G.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The fallback: the copy of the previous version entered by a jump with the *)
(* original arguments, after the frame is released and the callee-saved     *)
(* registers restored.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The standard ABI theorem of the copy with a SIMD-free frame. *)

let DMULC_FB_SHARP =
  X86_SIMD_SHARPEN_RULE
   (REWRITE_RULE[P256_DMUL_BYTES_LOADED_DATA] P256_DMUL_FB_STANDARD_CORRECT)
   (REWRITE_TAC[fst P256_DMUL_FB_EXEC] THEN
    X86_ADD_RETURN_STACK_TAC P256_DMUL_FB_EXEC
     (REWRITE_RULE[P256_DMUL_BYTES_LOADED_DATA; fst P256_DMUL_FB_EXEC]
      P256_DMUL_FB_CORRECT)
     `[RBX; RBP; R12; R13; R14; R15]` 2960);;

(* The table of the copy is the first 4096 bytes of the table, the table of G
   its first 16384 bytes, followed by the table program of
   p256_montjscalarmul. *)

let DMULC_TABLE_PREFIX = prove
 (`?rest. p256_montjscalarmuldouble_VARIABLE_TIME_table_data =
          APPEND p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data rest`,
  REWRITE_TAC[p256_montjscalarmuldouble_VARIABLE_TIME_table_data;
              p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data] THEN
  CONV_TAC BYTELIST_SUBLIST_CONV);;

let DMULC_TABLE_SPLIT = prove
 (`p256_montjscalarmuldouble_VARIABLE_TIME_table_data =
   APPEND p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data
          p256_montjscalarmul_tabprog_data`,
  REWRITE_TAC[p256_montjscalarmuldouble_VARIABLE_TIME_table_data;
              p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data;
              p256_montjscalarmul_tabprog_data; APPEND]);;

let DMULC_BYTES_LOADED_DATA =
  P256_DMUL_BYTES_LOADED_RULE p256_montjscalarmuldouble_VARIABLE_TIME_table_data;;

let DMULC_GBYTES_LOADED_DATA =
  P256_DMUL_BYTES_LOADED_RULE p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data;;

let DMULC_FB_TABLE_LOADED = prove
 (`!s t. bytes_loaded s t p256_montjscalarmuldouble_VARIABLE_TIME_table_data
         ==> read (memory :> bytes(t,4096)) s =
             num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `rest:byte list` SUBST1_TAC DMULC_TABLE_PREFIX THEN
  REWRITE_TAC[bytes_loaded_append; GSYM P256_DMUL_BYTES_LOADED_DATA] THEN
  SIMP_TAC[]);;

let DMULC_GTABLE_LENGTH = prove
 (`LENGTH p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data = 16384`,
  REWRITE_TAC[p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let DMULC_SPLIT_LOADED = prove
 (`!s t. bytes_loaded s t p256_montjscalarmuldouble_VARIABLE_TIME_table_data
         ==> read (memory :> bytes(t,16384)) s =
             num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data /\
             read (memory :> bytes(word_add t (word 16384),1616)) s =
             num_of_bytelist p256_montjscalarmul_tabprog_data`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DMULC_TABLE_SPLIT; bytes_loaded_append; DMULC_GTABLE_LENGTH] THEN
  REWRITE_TAC[GSYM DMULC_GBYTES_LOADED_DATA; GSYM JSM_TABPROG_BYTES_LOADED] THEN
  SIMP_TAC[]);;

(* The bytes_loaded fact of the copy of the previous version, from that of
   the whole code. *)

let DMULC_FB_LOADED =
  BYTES_LOADED_SUBPROGRAM_RULE
   (SPECL [`pc:num`; `tables:num`] p256_montjscalarmuldouble_VARIABLE_TIME_tmc)
   (GEN `pc:num`
     (SPECL [`pc:num`; `tables:num`]
            p256_montjscalarmuldouble_VARIABLE_TIME_fb_tmc))
   dmul_off_fb;;

(* ------------------------------------------------------------------------- *)
(* The frame of the main code. In the lemmas below, stackpointer is the      *)
(* bottom of the stack region used by the function (4872 bytes below the    *)
(* return address): the callees of the main code use the 400 bytes above    *)
(* it, the main code's frame starts at stackpointer + 400 (RSP after the     *)
(* allocation), with the argument pointers at + 400 .. + 424, F^2, 2 F^3,    *)
(* -2 F^3 at + 432, + 464, + 496, the scale F at + 528, the state (X, N, Z,  *)
(* L, G) at + 560, the table of P at + 720 and its temporaries at + 2768     *)
(* (then the digits at + 2768 and + 3288, the scalars at + 3808 and + 3848   *)
(* and the entry area at + 3920); the six callee-saved registers pushed at   *)
(* entry are at + 4824 (rbx) .. + 4864 (r15) and the return address at       *)
(* + 4872.                                                                   *)
(* ------------------------------------------------------------------------- *)

let dmulc_hyps =
 "ALL (nonoverlapping (stackpointer,4872))
      [(word pc,33078); (word tables,18000);
       (scalar,32); (point,96); (bscalar,32)] /\\
  ALL (nonoverlapping (res,96)) [(word pc,33078); (stackpointer,4880)] /\\
  riprel32_within_bounds tables (pc + 14363)";;

(* The facts kept throughout the main code: the code and the table, the
   frame, the saved registers and arguments, and the inputs (for the
   fallback). *)

let dmulc_frame =
 "bytes_loaded s (word pc)
    (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables) /\\
  read (memory :> bytes(word tables,18000)) s =
  num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\\
  read (memory :> bytes(word tables,4096)) s =
  num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data /\\
  read (memory :> bytes(word tables,16384)) s =
  num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data /\\
  read RSP s = word_add stackpointer (word 400) /\\
  read (memory :> bytes64 (word_add stackpointer (word 400))) s = res /\\
  read (memory :> bytes64 (word_add stackpointer (word 408))) s = scalar /\\
  read (memory :> bytes64 (word_add stackpointer (word 416))) s = point /\\
  read (memory :> bytes64 (word_add stackpointer (word 424))) s = bscalar /\\
  read (memory :> bytes64 (word_add stackpointer (word 4824))) s = rbx0 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4832))) s = rbp0 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4840))) s = r120 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4848))) s = r130 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4856))) s = r140 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4864))) s = r150 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4872))) s =
  returnaddress /\\
  bignum_from_memory (scalar,4) s = n /\\
  bignum_from_memory (point,4) s = x /\\
  bignum_from_memory (word_add point (word 32),4) s = y /\\
  bignum_from_memory (word_add point (word 64),4) s = z /\\
  bignum_from_memory (bscalar,4) s = m";;

(* The facts set up before the chain: the table pointer, the digits, the
   table of P (the number ta), F and its powers with their bounds and
   congruences (of the decoded values), and for the point P the table
   entries as multiples of P at the scale F. *)

let dmulc_setup =
 "read R15 s = word tables /\\
  read (memory :> bytes(word_add stackpointer (word 2768),514)) s =
  p256_wnaf_words 7 n 257 /\\
  read (memory :> bytes(word_add stackpointer (word 3288),514)) s =
  p256_wnaf_words 10 m 257 /\\
  read (memory :> bytes(word_add stackpointer (word 720),2048)) s = ta /\\
  bignum_from_memory (word_add stackpointer (word 528),4) s = f /\\
  bignum_from_memory (word_add stackpointer (word 432),4) s = f2 /\\
  bignum_from_memory (word_add stackpointer (word 464),4) s = f3x2 /\\
  bignum_from_memory (word_add stackpointer (word 496),4) s = nf3x2 /\\
  n < 2 EXP 256 /\\ m < 2 EXP 256 /\\
  f < p_256 /\\ f2 < p_256 /\\ f3x2 < p_256 /\\ nf3x2 < p_256 /\\
  (!e. e < 32 ==> p256_jsm_ent_x ta e < p_256 /\\ p256_jsm_ent_n ta e < p_256) /\\
  (p256_jsm_dec(&f2) == p256_jsm_dec(&f) pow 2) (mod &p_256) /\\
  (p256_jsm_dec(&f3x2) == &2 * p256_jsm_dec(&f) pow 3) (mod &p_256) /\\
  (p256_jsm_dec(&nf3x2) == --(&2 * p256_jsm_dec(&f) pow 3)) (mod &p_256) /\\
  (!P. P IN group_carrier p256_group /\\ represents_p256 P (x,y,z)
       ==> ~((p256_jsm_dec(&f) == &0) (mod &p_256)) /\\
           !e. e < 32
               ==> p256_jsm_pt (p256_jsm_dec(&f))
                    (group_zpow p256_group P (&(2 * e + 1)))
                    (p256_jsm_dec(&(p256_jsm_ent_x ta e)),
                     p256_jsm_dec(&(p256_jsm_ent_n ta e))))";;

(* The state (X, N, Z, L, G) at + 560. *)

let dmulc_state3 =
 "bignum_from_memory (word_add stackpointer (word 560),4) s = xs /\\
  bignum_from_memory (word_add stackpointer (word 592),4) s = ns /\\
  bignum_from_memory (word_add stackpointer (word 624),4) s = zs /\\
  bignum_from_memory (word_add stackpointer (word 656),4) s = ls /\\
  bignum_from_memory (word_add stackpointer (word 688),4) s = gs /\\
  xs < p_256 /\\ ns < p_256 /\\ zs < p_256";;

let dmulc_state = dmulc_state3 ^ " /\\ ls < p_256 /\\ gs <= p_256";;

(* The decoded state. *)

let dmulc_dstate =
 "(p256_jsm_dec(&xs),p256_jsm_dec(&ns),p256_jsm_dec(&zs),
   p256_jsm_dec(&ls),p256_jsm_dec(&gs))";;

(* The exponent (of G_256) of the accumulator after position i, for
   P = G_256^kp. *)

let dmulc_exp i =
  "(kp * p256_wnaf_top 7 n " ^ i ^ " + p256_wnaf_top 10 m " ^ i ^ ")";;

let dmulc_final =
 "read RIP s = returnaddress /\\
  read RSP s = word_add stackpointer (word 4880) /\\
  read RBX s = rbx0 /\\ read RBP s = rbp0 /\\ read R12 s = r120 /\\
  read R13 s = r130 /\\ read R14 s = r140 /\\ read R15 s = r150 /\\
  (!P. P IN group_carrier p256_group /\\ represents_p256 P (x,y,z)
       ==> represents_p256
            (group_mul p256_group (group_pow p256_group P n)
                                  (group_pow p256_group G_256 m))
            (bignum_triple_from_memory(res,4) s))";;

let dmulc_cframe =
 "MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
  MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
  MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
  MAYCHANGE [memory :> bytes(res,96); memory :> bytes(stackpointer,4872)]";;

let dmulc_vars =
 "res scalar point bscalar n x y z m tables pc stackpointer returnaddress
  rbx0 rbp0 r120 r130 r140 r150";;

(* The goal: from the precondition pre (with the extra variables vs), the
   final postcondition under the frame. *)

let dmulc_goal vs pre =
  parse_term
   ("!" ^ dmulc_vars ^ " " ^ vs ^ ".\n" ^ dmulc_hyps ^
    "\n==> ensures x86 (\\s. " ^
    pre ^ ")\n (\\s. " ^ dmulc_final ^ ")\n (" ^ dmulc_cframe ^ ")");;

(* A goal with extra variables vs, extra hypotheses hyps (starting with
   " /\\ ") and precondition pre. *)

let dmulc_mk vs hyps pre =
  parse_term
   ("!" ^ dmulc_vars ^ " " ^ vs ^ ".\n" ^ dmulc_hyps ^ hyps ^
    "\n==> ensures x86 (\\s. " ^ pre ^ ")\n (\\s. " ^ dmulc_final ^
    ")\n (" ^ dmulc_cframe ^ ")");;

let dmulc_setup_vars = "ta f f2 f3x2 nf3x2";;
let dmulc_state_vars = "c xs ns zs ls gs";;

(* The loop head, after position i (r12 = i), with the state of
   (-1)^c * G_256^(kp * T_n(i) + T_m(i)). *)

let dmulc_loop_tm =
  dmulc_mk (dmulc_setup_vars ^ " " ^ dmulc_state_vars) " /\\ c <= 1"
   (dmulc_frame ^ " /\\\n" ^ dmulc_setup ^ " /\\\n" ^
    "read RIP s = word(pc + 531) /\\ read R12 s = word i /\\
     read R13 s = word c /\\\n" ^ dmulc_state ^ " /\\
     (!P kp. P IN group_carrier p256_group /\\
             represents_p256 P (x,y,z) /\\
             P = group_zpow p256_group G_256 kp
             ==> p256_jsm_state (p256_jsm_dec(&f))
                  (group_zpow p256_group G_256
                    ((-- &1) pow c * " ^ dmulc_exp "i" ^ "))
                  " ^ dmulc_dstate ^ ")");;

(* The digit of bscalar at position i (r12 = i), the state of (-1)^c *
   G_256^(2 * E(i+1) + kp * d) with d the digit of scalar at i, in the form
   (X, N, Z) at least, and with L, G if the digit of bscalar is zero. *)

let dmulc_gdigit_tm =
  let pt = "group_zpow p256_group G_256
                    ((-- &1) pow c * (&2 * " ^ dmulc_exp "(i + 1)" ^
                    " + kp * p256_wnaf_digit 7 n i))" in
  dmulc_mk (dmulc_setup_vars ^ " " ^ dmulc_state_vars) " /\\ c <= 1"
   (dmulc_frame ^ " /\\\n" ^ dmulc_setup ^ " /\\\n" ^
    "read RIP s = word(pc + 731) /\\ read R12 s = word i /\\
     read R13 s = word c /\\\n" ^ dmulc_state3 ^ " /\\
     (p256_wnaf_digit 10 m i = &0 ==> ls < p_256 /\\ gs <= p_256) /\\
     (!P kp. P IN group_carrier p256_group /\\
             represents_p256 P (x,y,z) /\\
             P = group_zpow p256_group G_256 kp
             ==> p256_jsm_pt (p256_jsm_dec(&f) * p256_jsm_dec(&zs)) (" ^ pt ^ ")
                  (p256_jsm_dec(&xs),p256_jsm_dec(&ns)) /\\
                 (p256_wnaf_digit 10 m i = &0
                  ==> p256_jsm_state (p256_jsm_dec(&f)) (" ^ pt ^ ")
                       " ^ dmulc_dstate ^ "))");;

(* The digits above position t zero (t <= 256). *)

let dmulc_top_hyps t =
  " /\\ " ^ t ^ " <= 256 /\\
   (!i. " ^ t ^ " < i /\\ i <= 256
        ==> p256_wnaf_digit 7 n i = &0 /\\ p256_wnaf_digit 10 m i = &0)";;

(* The start at the top position t (r12 = t, a digit nonzero at t). *)

let dmulc_start_tm =
  dmulc_mk dmulc_setup_vars
   (dmulc_top_hyps "t" ^
    " /\\ ~(p256_wnaf_digit 7 n t = &0 /\\ p256_wnaf_digit 10 m t = &0)")
   (dmulc_frame ^ " /\\\n" ^ dmulc_setup ^ " /\\\n" ^
    "read RIP s = word(pc + 381) /\\ read R12 s = word t");;

(* The search for the top position, at position j (r12 = j). *)

let dmulc_search_tm =
  dmulc_mk dmulc_setup_vars (dmulc_top_hyps "j")
   (dmulc_frame ^ " /\\\n" ^ dmulc_setup ^ " /\\\n" ^
    "read RIP s = word(pc + 348) /\\ read R12 s = word j");;

(* ------------------------------------------------------------------------- *)
(* The fallback exit: from the fallback label of the main code, the 12       *)
(* instructions that release the frame and restore the arguments and the     *)
(* callee-saved registers, then the copy of the previous version.            *)
(* ------------------------------------------------------------------------- *)

let dmulc_fbexit_goal =
  dmulc_goal "" (dmulc_frame ^ " /\\ read RIP s = word(pc + 949)");;

let DMULC_FALLBACK_EXIT = prove
 (dmulc_fbexit_goal,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`; `n:num`;
    `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`;
    `r120:int64`; `r130:int64`; `r140:int64`; `r150:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--12) THEN
  MP_TAC(SPECL [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
                `n:num`; `x:num,y:num,z:num`; `m:num`; `tables:num`;
                `pc + 14336`; `word_add stackpointer (word 4872):int64`;
                `returnaddress:int64`] DMULC_FB_SHARP) THEN
  REWRITE_TAC[fst P256_DMUL_FB_EXEC; ALL; NONOVERLAPPING_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[ARITH_RULE `(pc + 14336) + 27 = pc + 14363`] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  X86_BIGSTEP_TAC P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC "s13" THENL
   [REWRITE_TAC[C_ARGUMENTS; PAIR_EQ; bignum_triple_from_memory;
                BIGNUM_FROM_MEMORY_BYTES;
                WORD_RULE `word(8 * 4) = word 32 /\
                           word(16 * 4) = word 64`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP DMULC_FB_LOADED);
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local recoding routine with 16-bit digit stores (the routine of the   *)
(* previous version with mov [rdi+2*r11],dx for mov [rdi+r11],dl), for       *)
(* widths up to 15. The lemmas are those of the byte version with the bound  *)
(* on w raised.                                                              *)
(* ------------------------------------------------------------------------- *)

let DMULC_RECODE_INIT = prove
 (`!w. w < 16
       ==> 2 <= w
       ==> word_zx (word_sub (word_zx (word_zx (word_zx (word w:int64):int32)
                                                :int64):int32)
                              (word 1)):int64 = word(w - 1) /\
           word_shl (word 1:int64)
             (val (word (val (word_zx (word_sub (word_zx (word_zx (word_zx
                (word w:int64):int32):int64):int32) (word 1)):int64) MOD 256)
                :byte) MOD 64) =
           word(2 EXP (w - 1)) /\
           word_sub (word_shl (word 1:int64)
             (val (word (val (word_zx (word_zx (word w:int64):int32):int64)
                         MOD 256):byte) MOD 64)) (word 1) =
           word(2 EXP w - 1)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

let DMULC_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 15 /\ i < 257
        ==> word_add
             (if bit 0 (word_ushr (word (p256_wnaf_win w k i):int64) 0)
              then word_and (word (p256_wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (p256_wnaf_win w k i)) 1)
             (word_and
               (word_neg
                (word_zx (word_and
                  (word_zx (word_ushr
                             (word (bigdigit k ((i + w) DIV 64)):int64)
                             (val (word ((i + w) MOD 256):byte) MOD 64)):int32)
                  (word 1)):int64))
               (word (2 EXP (w - 1)))) =
            word (p256_wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[P256_DMUL_RECODE_BIT; WORD_AND_MASK; WORD_USHR_ZERO;
              BIT_LSB_WORD] THEN
  REWRITE_TAC[GSYM ADD1; p256_wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(p256_wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[P256_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 15 ==> w <= 64`];
    SUBGOAL_THEN `p256_wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[P256_DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

let DMULC_RECODE_DIGIT = prove
 (`!w k i.
        2 <= w /\ w <= 15
        ==> (if ~bit 0 (word_ushr (word (p256_wnaf_win w k i):int64) 0)
             then word 0
             else word_add
                   (word_neg
                     (word_add
                       (word_and (word (p256_wnaf_win w k i))
                                 (word (2 EXP (w - 1))))
                       (word (val (word_and (word (p256_wnaf_win w k i))
                                            (word (2 EXP (w - 1))):int64)))))
                   (word (p256_wnaf_win w k i))) =
            iword(p256_wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_USHR_ZERO; BIT_LSB_WORD; p256_wnaf_digit] THEN
  ASM_CASES_TAC `ODD(p256_wnaf_win w k i)` THEN
  ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[P256_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 15 ==> w <= 64`] THEN
  REWRITE_TAC[WORD_VAL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM MULT_2; GSYM(CONJUNCT2 EXP)] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> SUC(w - 1) = w`] THEN
    REWRITE_TAC[WORD_RULE `word_add (word_neg x) y = word_sub y x`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_ADD_0; WORD_NEG_0; GSYM WORD_IWORD]]);;

let DMULC_READ_MEMORY_BYTES_BYTES16 = prove
 (`!(a:int64) s.
      read (memory :> bytes(a,2)) s = val(read (memory :> bytes16 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `2`; `read memory s`] READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let DMULC_READ_MEMORY_BYTES_STEP2 = prove
 (`!a i s. read (memory :> bytes(a,2 * (i + 1))) s =
           read (memory :> bytes(a,2 * i)) s +
           2 EXP (16 * i) *
           val(read (memory :> bytes16 (word_add a (word(2 * i)))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 * (i + 1) = 2 * i + 2`;
              ARITH_RULE `16 * i = 8 * (2 * i)`] THEN
  REWRITE_TAC[GSYM DMULC_READ_MEMORY_BYTES_BYTES16] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;

(* The proof of DMULC_RECODE16_MEMSAFE, for the subroutine at pc + entry
   of the code with execution theorem exec (after
   P256_DMC_RECODE_MEMSAFE_TAC). *)

let DMC_RECODE16_MEMSAFE_TAC exec entry =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_WHILE_PUP_TAC `257` (pcplus(entry + 0x28)) (pcplus(entry + 0x70))
   `\i s. (read RDI s = out /\ read RSI s = sc /\ read R8 s = word w /\
           read R9 s = word 0 /\ read R10 s = word(2 EXP (w - 1)) /\
           read RAX s = word(p256_wnaf_win w k i) /\ read R11 s = word i /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read (memory :> bytes(sc,40)) s = k /\
           read (memory :> bytes(out,2 * i)) s = p256_wnaf_words w k i /\
           (exists ea. read events s = APPEND ea e /\
                       memaccess_inbounds ea [sc,40; out,514; stackpointer,8]
                                             [out,514])) /\
          (read ZF s <=> i = 257)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `40 = 8 * 5`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
      ALL_TAC] THEN
    X86_STEPS_TAC exec (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; READ_MEMORY_BYTES_TRIVIAL] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC THEN
    MP_TAC(SPEC `w:num` DMULC_RECODE_INIT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `w < 16 <=> w <= 15`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[WORD_AND_MASK_WORD; p256_wnaf_win; VAL_WORD_BIGDIGIT] THEN
    REWRITE_TAC[p256_wnaf_words; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
    ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 15 ==> MIN 64 w = w`];

    (*** Loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    VAL_INT64_TAC `i:num` THEN VAL_INT64_TAC `w:num` THEN
    REWRITE_TAC[DMULC_READ_MEMORY_BYTES_STEP2] THEN
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--12) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    SUBGOAL_THEN `read RDX s12:int64 = word((i + w) DIV 64)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[P256_DMUL_WORD_USHR_WORD_SMALL;
                   ARITH_RULE `i < 257 /\ w <= 15 ==> i + w < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RDX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 15` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + w) DIV 64 < 5` ASSUME_TAC THENL
     [UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 15` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64 (word_add sc (word(8 * ((i + w) DIV 64))))) s12 =
      word(bigdigit k ((i + w) DIV 64))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `40 = 8 * 5`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 257 /\ w <= 15 ==> (i + w) DIV 64 < 5`] THEN
      REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `read RCX s12:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RCX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 15` THEN ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec (13--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[DMULC_RECODE_WIN; DMULC_RECODE_DIGIT; P256_DMUL_ZF_257] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; p256_wnaf_words] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_16; DIMINDEX_32;
                DIMINDEX_64; MOD_MOD_EXP_MIN; MOD_MOD_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit and return ***)

    REWRITE_TAC[ARITH_RULE `2 * 257 = 514`] THEN
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC];;

let DMULC_RECODE16_MEMSAFE = prove
 (`!out sc w k pc tables stackpointer returnaddress e.
        2 <= w /\ w <= 15 /\ k < 2 EXP 256 /\
        nonoverlapping (out,514) (word pc,33078) /\
        nonoverlapping (out,514) (sc,40) /\
        nonoverlapping (out,514) (stackpointer,8)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables) /\
                  read RIP s = word(pc + 1020) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RDI s = out /\ read RSI s = sc /\ read RDX s = word w /\
                  bignum_from_memory (sc,5) s = k /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  read (memory :> bytes(out,514)) s = p256_wnaf_words w k 257 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,40; out,514; stackpointer,8]
                                          [out,514])
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,514)])`,
  DMC_RECODE16_MEMSAFE_TAC P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC 1020);;

let DMULC_RECODE16_CORRECT = prove
 (`!out sc w k pc tables stackpointer returnaddress.
        2 <= w /\ w <= 15 /\ k < 2 EXP 256 /\
        nonoverlapping (out,514) (word pc,33078) /\
        nonoverlapping (out,514) (sc,40) /\
        nonoverlapping (out,514) (stackpointer,8)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables) /\
                  read RIP s = word(pc + 1020) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RDI s = out /\ read RSI s = sc /\ read RDX s = word w /\
                  bignum_from_memory (sc,5) s = k)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  read (memory :> bytes(out,514)) s = p256_wnaf_words w k 257)
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,514)])`,
  P256_DMC_RECODE_CORRECT_TAC DMULC_RECODE16_MEMSAFE);;

(* ------------------------------------------------------------------------- *)
(* Reading the 16-bit digits.                                                *)
(* ------------------------------------------------------------------------- *)

let DMULC_READ_WNAF_WORD = prove
 (`!a w k j s.
     read (memory :> bytes(a,514)) s = p256_wnaf_words w k 257 /\ j < 257
     ==> read (memory :> bytes16 (word_add a (word(2 * j)))) s =
         word_zx(iword(p256_wnaf_digit w k j):int64)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[GSYM DMULC_READ_MEMORY_BYTES_BYTES16] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP P256_WNAF_WORDS_DIGIT th)]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `16 * j = 8 * (2 * j)`; READ_BYTES_DIV;
              ARITH_RULE `65536 = 2 EXP (8 * 2)`] THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN
  AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* The digit word at index i of the arrays at stackpointer + 400 + disp (the
   frame at stackpointer + 400, the array at disp in it), with the address in
   the form of the simulation of [rsp+2*r12+disp]. *)

let DMULC_DIGIT_ADDR = prove
 (`!sp:int64 b i d.
     b = 400 + d
     ==> word_add (word_add sp (word b)) (word (2 * i)) =
         word_add sp (word (400 + 2 * i + d))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let DMULC_DIGIT_FACT_TAC n itm disp w k =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let base = mk_small_numeral(400 + disp) and dn = mk_small_numeral disp in
  let a = mk_comb(`word_add stackpointer:int64->int64`,
                  mk_comb(`word:num->int64`,base)) in
  let addth = MP (SPECL [`stackpointer:int64`; base; itm; dn] DMULC_DIGIT_ADDR)
                (EQT_ELIM(NUM_REDUCE_CONV
                  (mk_eq(base,mk_binop `(+):num->num->num` `400` dn)))) in
  MP_TAC(SPECL [a; w; k; itm; s] DMULC_READ_WNAF_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[addth] THEN DISCH_TAC;;

let DMULC_DIGITS_FACTS_TAC n itm =
  DMULC_DIGIT_FACT_TAC n itm 2368 `7` `n:num` THEN
  DMULC_DIGIT_FACT_TAC n itm 2888 `10` `m:num`;;

(* The digits are small: below 2^15 in absolute value. *)

let DMULC_DIGIT_SMALL = prove
 (`!w k j. 2 <= w /\ w <= 15 ==> abs(p256_wnaf_digit w k j) < &32768`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] P256_WNAF_DIGIT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(INT_ARITH
   `b <= &32768 ==> a < b ==> a:int < &32768`) THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS `2 EXP 15` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let DMULC_DIGIT_ODD_CASES = prove
 (`!w k j. 2 <= w /\ ~(p256_wnaf_digit w k j = &0)
           ==> ?idx. idx < 2 EXP (w - 2) /\
                     (p256_wnaf_digit w k j = &(2 * idx + 1) \/
                      p256_wnaf_digit w k j = --(&(2 * idx + 1)))`,
  MESON_TAC[P256_WNAF_DIGIT_CASES]);;

(* The digit word as loaded by movzx (zero-extended twice) and by movsx. *)

let DMULC_WORD16_IWORD = prove
 (`!d. abs d < &32768 ==> word_zx(iword d:int64):int16 = iword d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; WORD_IWORD; IWORD_EQ; DIMINDEX_16] THEN
  MP_TAC(ISPEC `d:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(m:int) divides n ==> (a == b) (mod n) ==> (a == b) (mod m)`) THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `16 + 48`); INT_POW_ADD] THEN
  CONV_TAC INTEGER_RULE);;

let DMULC_DIGIT_ZX_ZERO = prove
 (`!d. abs d < &32768
       ==> (val(word_zx(word_zx(word_zx(word_zx(iword d:int64):int16):int32)
                :int64):int32) = 0 <=> d = &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DMULC_WORD16_IWORD] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `iword d:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  SIMP_TAC[MOD_LT;
           ARITH_RULE `n < 2 EXP 16 ==> n < 2 EXP 32 /\ n < 2 EXP 64`] THEN
  DISCH_TAC THEN REWRITE_TAC[VAL_EQ_0; GSYM IVAL_EQ_0] THEN
  MATCH_MP_TAC(INT_ARITH `x:int = d ==> (x = &0 <=> d = &0)`) THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let DMULC_DIGIT_SX = prove
 (`!d. abs d < &32768
       ==> word_sx(word_zx(iword d:int64):int16):int32 = iword d`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DMULC_WORD16_IWORD] THEN
  REWRITE_TAC[word_sx] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let DMULC_DIGITS_OR_ZERO = prove
 (`!dp dg.
     abs dp < &32768 /\ abs dg < &32768
     ==> (val(word_or
               (word_zx(word_zx(word_zx(word_zx(iword dp:int64):int16):int32)
                  :int64):int32)
               (word_zx(word_zx(word_zx(word_zx(iword dg:int64):int16):int32)
                  :int64):int32)) = 0 <=>
          dp = &0 /\ dg = &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_SIMP_TAC[DMULC_DIGIT_ZX_ZERO]);;

let DMULC_ZX32_ZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  CONV_TAC WORD_BLAST);;

let DMULC_DIGIT32_ZERO = prove
 (`!d. abs d < &32768 ==> (val(iword d:int32) = 0 <=> d = &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; GSYM IVAL_EQ_0] THEN
  MATCH_MP_TAC(INT_ARITH `x:int = d ==> (x = &0 <=> d = &0)`) THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

(* The parity register after xor r13d,1 *)

let DMULC_XOR1 = prove
 (`!c. c <= 1
       ==> word_zx(word_xor (word_zx (word c:int64):int32) (word 1)):int64 =
                  word(1 - c)`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
   `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* The absolute value of a digit as computed by mov eax,r14d; neg eax;
   cmovs eax,r14d (with the zero-extensions collapsed by DMULC_ZX32_ZX). *)

let DMULC_IVAL_IWORD32 = prove
 (`!d. abs d < &32768 ==> ival(iword d:int32) = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

let DMULC_ABS32 = prove
 (`!d. abs d < &32768
       ==> (if ival(word_neg(iword d:int32)) < &0 then iword d:int32
            else word_neg(iword d:int32)) = iword(abs d):int32`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IWORD_INT_NEG] THEN
  SUBGOAL_THEN `abs(--d:int) < &32768` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ASM_SIMP_TAC[DMULC_IVAL_IWORD32]] THEN
  COND_CASES_TAC THEN AP_TERM_TAC THEN ASM_INT_ARITH_TAC);;

(* The sign flag (d < 0) XOR (c = 1) of shr r,31; xor r,r13d. *)

let DMULC_USHR31 = prove
 (`!d. abs d < &32768
       ==> word_ushr (iword d:int32) 31 = word(bitval(d < &0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `d < &0 <=> ival(iword d:int32) < &0` SUBST1_TAC THENL
   [ASM_SIMP_TAC[DMULC_IVAL_IWORD32]; ALL_TAC] THEN
  SPEC_TAC(`iword d:int32`,`x:int32`) THEN
  REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_BLAST);;

let DMULC_SIGNFLAG = prove
 (`!d c. abs d < &32768 /\ c <= 1
         ==> word_xor (word_ushr (iword d:int32) 31) (word_zx (word c:int64)) =
             word(bitval(~(d < &0 <=> c = 1)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DMULC_USHR31] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
   `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  ASM_CASES_TAC `d:int < &0` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES; ARITH_EQ] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

let DMULC_ZX_BITVAL = prove
 (`!b. word_zx(word(bitval b):int32):int64 = word(bitval b)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV);;

let DMULC_WORD_ADD_ADD = prove
 (`!(a:int64) b c.
      word_add (word_add a (word b)) (word c) = word_add a (word (b + c))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Calls of the routines of the copy of the local routines of                *)
(* p256_montjscalarmul from the main code: the routines blob is at offset    *)
(* dmul_off_jsm of the code; the routines are simulated by their theorems on *)
(* the blob (instantiated at the blob's address) and the field operations by *)
(* the sharpened theorems of the library code (at the blob address plus      *)
(* their offsets).                                                           *)
(* ------------------------------------------------------------------------- *)

let dmul_blob = dmul_off_jsm;;

let dmul_tmc' =
  SPECL [`pc:num`; `tables:num`] p256_montjscalarmuldouble_VARIABLE_TIME_tmc;;

let dmul_rd r =
  mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,r),
          `s:x86state`);;

let dmul_tail off =
  [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
   `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

(* The bytes_loaded fact of the blob, from that of the whole code. *)

let DMULC_BLOB_LOADED =
  BYTES_LOADED_SUBPROGRAM_RULE dmul_tmc' p256_montjscalarmul_routines_mc
    dmul_blob;;

(* A call of a routine of the blob: the call instruction is stepped, then the
   routine's theorem th is instantiated (with the ilist terms evaluated in
   the state before the call) and applied. *)

let DMULC_RCALL_TAC th ilist =
  JSM_GCALL_TAC (dmul_tmc',P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
                 dmul_blob,p256_montjscalarmul_routines_mc)
    th (ilist @ dmul_tail dmul_blob);;

(* A call of a field operation op (mul, sqr, add, neg, optneg) of the blob. *)

let DMULC_FCALL_TAC op (asl,w) =
  let n = jsm_state_num (asl,w) in
  let off,submc,subth,nargs = jsm_callee op in
  (X86_STEPS_TAC P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+1] THEN
   X86_SUBROUTINE_SIM_TAC
     (dmul_tmc',P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC,dmul_blob + off,
      submc,subth)
     (jsm_ilist op (dmul_blob + off)) (n+2)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Helpers for the chain lemmas.                                             *)
(* ------------------------------------------------------------------------- *)

let DMULC_EXEC = P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC;;

let dmulc_main_vars =
  [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`; `n:num`;
   `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
   `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`;
   `r120:int64`; `r130:int64`; `r140:int64`; `r150:int64`];;

let dmulc_svars = [`ta:num`; `f:num`; `f2:num`; `f3x2:num`; `nf3x2:num`];;
let dmulc_stvars = [`c:num`; `xs:num`; `ns:num`; `zs:num`; `ls:num`; `gs:num`];;

let DMULC_INTRO_TAC vs =
  MAP_EVERY X_GEN_TAC (dmulc_main_vars @ vs) THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES];;

(* Rewrite the assumption matching pat (at its state) with ths, keeping it a
   plain assumption (the simulation needs that for the RIP). *)

let DMULC_ASM_TAC pat ths =
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] pat) o concl)) THEN
  ASM_SIMP_TAC ths THEN DISCH_TAC;;

let dmulc_rip n = vsubst [mk_var("s"^string_of_int n,`:x86state`),`s:x86state`]
                   `read RIP s = a`;;
let dmulc_reg r n =
  vsubst [mk_var("s"^string_of_int n,`:x86state`),`s:x86state`]
   (mk_eq(mk_comb(mk_comb(
      `read:(x86state,int64)component->x86state->int64`,r),`s:x86state`),
      `a:int64`));;

let DMULC_RIP_TAC n ths = DMULC_ASM_TAC (dmulc_rip n) ths;;
let DMULC_REG_TAC r n ths = DMULC_ASM_TAC (dmulc_reg r n) ths;;

(* The 4-word reads of the state slots at s_n, as terms. *)

let dmulc_slot n off =
  vsubst [mk_var("s"^string_of_int n,`:x86state`),`s:x86state`;
          mk_small_numeral off,`k:num`]
   `read (memory :> bytes (word_add stackpointer (word k),8 * 4)) s`;;

let dmulc_state_terms n = map (dmulc_slot n) [560;592;624;656;688];;

(* The abs bounds of the two digits at position i. *)

let DMULC_DIGIT_BOUNDS_TAC itm =
  SUBGOAL_THEN
   (subst [itm,`i:num`]
     `abs(p256_wnaf_digit 7 n i) < &32768 /\
      abs(p256_wnaf_digit 10 m i) < &32768`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DMULC_DIGIT_SMALL THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Tactics for the chain lemmas: the end of a lemma (its final state), the   *)
(* jump to another lemma, the zero test of z after an addition, the          *)
(* abbreviation of the state, and the routine calls.                         *)
(* ------------------------------------------------------------------------- *)

let DMULC_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
  ASM_REWRITE_TAC[];;

(* Jump at state n to the lemma th (a dmulc goal) instantiated with the
   extra terms vs: its hypotheses are discharged, the part of its
   precondition not following from the assumptions is left to ptac. *)

let DMULC_JUMP_TAC th vs n ptac =
  MP_TAC(SPECL (dmulc_main_vars @ vs) th) THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; BIGNUM_FROM_MEMORY_BYTES;
              ARITH_RULE `1 - c <= 1`; LE_0] THEN
  ASM_REWRITE_TAC[] THEN
  X86_BIGSTEP_TAC DMULC_EXEC ("s"^string_of_int(n+1)) THEN
  (fun (asl,w) ->
     if (try fst(dest_const(fst(strip_comb w))) = "eventually"
         with Failure _ -> false)
     then DMULC_FINISH_TAC (asl,w) else ptac (asl,w));;

(* The zero test of z (at + 624) after an addition, from state n: the words
   of z are digitized, the 5 instructions stepped, and the RIP rewritten so
   that the test is z = 0 (z the abbreviation of the 4-word read). *)

let DMULC_ZTEST_TAC n =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  BIGNUM_LDIGITIZE_TAC "zz_"
   (vsubst [sv,`s:x86state`]
     `read (memory :> bytes (word_add stackpointer (word 624),8 * 4)) s`) THEN
  X86_STEPS_TAC DMULC_EXEC ((n+1)--(n+5)) THEN
  DMULC_RIP_TAC (n+5) [P256_DMUL_OR4_EQ_0];;

(* After the zero test, the 4-word read of z at state n as the variable zv
   again. *)

let DMULC_ZRESTORE_TAC n zv =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let tm = vsubst [sv,`s:x86state`]
    `read (memory :> bytes (word_add stackpointer (word 624),8 * 4)) s` in
  SUBGOAL_THEN (mk_eq(tm,zv)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* Abbreviations of the 4-word reads at the offsets (name, offset) l, and of
   the state (X, N, Z, L, G) with the names xs, ... followed by sfx. *)

let DMULC_ABBREVS_TAC n l =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  MAP_EVERY (fun (nm,k) ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [sv,`s:x86state`; mk_small_numeral k,`k:num`]
       `read (memory :> bytes (word_add stackpointer (word k),8 * 4)) s`))) l;;

let DMULC_STATE_ABBREV_TAC n sfx =
  DMULC_ABBREVS_TAC n
   (map (fun (a,k) -> (a^sfx,k))
        [("xs",560);("ns",592);("zs",624);("ls",656);("gs",688)]);;

(* The routines of the chain and their arguments. *)

let DMULC_DBLTAN_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P256_MONTJSCALARMUL_DBLTAN;;

let DMULC_DBL_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P256_MONTJSCALARMUL_DBL;;

let DMULC_MADD_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P256_MONTJSCALARMUL_MADD;;

let DMULC_END_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P256_MONTJSCALARMUL_END;;

let DMULC_START_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P256_MONTJSCALARMUL_START;;

let DMULC_TABLE_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P256_MONTJSCALARMUL_TABLE;;

let dmulc_st_ilist =
  [dmul_rd `RDI`] @
  map (fun k -> jsm_mrd (dmul_rd `RDI`) k 32) [0;32;64;96;128];;

let dmulc_madd_ilist =
  [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`;
   jsm_mrd (dmul_rd `RDI`) 0 32; jsm_mrd (dmul_rd `RDI`) 32 32;
   jsm_mrd (dmul_rd `RDI`) 64 32; jsm_mrd (dmul_rd `RSI`) 0 32;
   jsm_mrd (dmul_rd `RDX`) 0 32];;

let dmulc_end_ilist =
  [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`; dmul_rd `RCX`;
   jsm_mrd (dmul_rd `RSI`) 0 32; jsm_mrd (dmul_rd `RSI`) 32 32;
   jsm_mrd (dmul_rd `RSI`) 64 32; jsm_mrd (dmul_rd `RDX`) 0 32];;

let dmulc_start_ilist =
  [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`;
   jsm_mrd (dmul_rd `RSI`) 0 32; jsm_mrd (dmul_rd `RSI`) 32 32;
   jsm_mrd (dmul_rd `RDX`) 0 32];;

let dmulc_table_ilist =
  [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`;
   jsm_mrd (dmul_rd `RSI`) 0 32; jsm_mrd (dmul_rd `RSI`) 32 32;
   jsm_mrd (dmul_rd `RSI`) 64 32];;

(* The 4-word reads at the addresses a of l at state n as the variables v
   (after they were digitized). *)

let DMULC_RESTORE_TAC n l =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  MAP_EVERY (fun (a,v) ->
    let tm = subst [sv,`s:x86state`; a,`a:int64`]
      `read (memory :> bytes (a,8 * 4)) s` in
    SUBGOAL_THEN (mk_eq(tm,v)) ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC]) l;;

(* ------------------------------------------------------------------------- *)
(* The static table: entry i (i < 256) is (2 * i + 1) * G_256 in affine      *)
(* coordinates in the Montgomery domain.                                     *)
(* ------------------------------------------------------------------------- *)

let DMULC_GTABLE_THM = prove
 (`!wpc s. read (memory :> bytes(wpc,16384)) s =
           num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data
           ==> !i. i < 256
                   ==> represents2_p256
                        (group_pow p256_group G_256 (2 * i + 1))
                        (bignum_from_memory (word_add wpc (word(64 * i)),4) s,
                         bignum_from_memory
                          (word_add wpc (word(64 * i + 32)),4) s)`,
  P256_DMUL_GTABLE_TAC DMULC_GTABLE_POINTS DMULC_GBYTES_LOADED_DATA
    p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data);;

let DMULC_GTABLE_TABOK = prove
 (`!wpc s. read (memory :> bytes(wpc,16384)) s =
           num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data
           ==> p256_dmul_mont_tabok G_256 256
                (num_of_bytelist
                  p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `16384 = 64 * 256`] THEN
  MATCH_MP_TAC P256_DMUL_MONT_TABOK_MEMORY THEN MATCH_MP_TAC DMULC_GTABLE_THM THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* The entry j of the static table in a state where it is loaded. *)

let DMULC_GENTRY_TAC =
  FIRST_ASSUM(MP_TAC o SPEC `j:num` o REWRITE_RULE[p256_dmul_mont_tabok] o
              MATCH_MP DMULC_GTABLE_TABOK) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Small lemmas for the entries and the calls.                               *)
(* ------------------------------------------------------------------------- *)

(* The Montgomery product as the library routine states it. *)

let DMULC_MUL_NODE = prove
 (`!a b. &((inverse_mod p_256 (2 EXP 256) * a * b) MOD p_256):int =
         p256_jsm_mul (&a) (&b)`,
  REWRITE_TAC[p256_jsm_mul; GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL]);;

let DMULC_SQR_NODE = prove
 (`!a. &((inverse_mod p_256 (2 EXP 256) * a EXP 2) MOD p_256):int =
       p256_jsm_sqr (&a)`,
  REWRITE_TAC[p256_jsm_sqr; GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW]);;

let DMULC_ADD_NODE = prove
 (`!a b. &((a + b) MOD p_256):int = p256_jsm_add (&a) (&b)`,
  REWRITE_TAC[p256_jsm_add; GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD]);;

(* The congruences of the plain field operations. *)

let DMULC_CONG_ADD = el 0 (CONJUNCTS JSM_OP_CONGS);;
let DMULC_CONG_SUB = el 1 (CONJUNCTS JSM_OP_CONGS);;
let DMULC_CONG_NEG = el 2 (CONJUNCTS JSM_OP_CONGS);;
let DMULC_CONG_MUL = el 3 (CONJUNCTS JSM_OP_CONGS);;
let DMULC_CONG_SQR = el 4 (CONJUNCTS JSM_OP_CONGS);;

(* The entry offset 64 * e for the digit d = +/-(2e+1), as computed by
   mov eax,r14d; neg eax; cmovs eax,r14d; sub eax,1; shl eax,5 (with the
   zero-extensions collapsed by DMULC_ZX32_ZX), and for a positive digit
   by lea eax,[r14-1]; shl eax,5. *)

let DMULC_OFFSET32_SUB = prove
 (`!e. e < 256
       ==> word_zx(word_shl (word_sub (iword(&(2 * e + 1)):int32) (word 1)) 5)
           :int64 = word(64 * e)`,
  REWRITE_TAC[GSYM WORD_IWORD] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let DMULC_OFFSET32_POS = prove
 (`!e. e < 256
       ==> word_zx (word_shl (word_zx (word_zx (word_sx (word_add
              (word_zx (iword (&(2 * e + 1)):int32):int64)
              (word 18446744073709551615)):int32):int64):int32) 5):int64 =
           word(64 * e)`,
  REWRITE_TAC[GSYM WORD_IWORD] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let DMULC_OFFSET32 = prove
 (`!d e. (d = &(2 * e + 1) \/ d = --(&(2 * e + 1))) /\ e < 256
         ==> word_zx(word_shl
               (word_sub (if ival(word_neg(iword d:int32)) < &0
                          then iword d:int32
                          else word_neg(iword d:int32)) (word 1))
               5):int64 =
             word(64 * e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `abs d = &(2 * e + 1):int /\ abs d < &32768`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[DMULC_ABS32; DMULC_OFFSET32_SUB]]);;

let DMULC_NEG_BITVAL_EQ_0 = prove
 (`!b. word_neg(word(bitval b)):int64 = word 0 <=> ~b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let DMULC_WORD_SUB1 = prove
 (`!i. word_sub (word(i + 1)) (word 1):int64 = word i`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let DMULC_PTAB_ADDR = prove
 (`!(sp:int64) x. word_add (word_add sp (word 400)) (word (x + 320)) =
                  word_add sp (word (720 + x))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let DMULC_NEGM_EQ = prove
 (`!c. c <= 1 ==> (word c:int64 = word 0 <=> c = 0)`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
   (ARITH_RULE `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* The bounds of the entry e of the table of P. *)

let DMULC_PENT_BOUNDS_TAC =
  SUBGOAL_THEN `p256_jsm_ent_x ta e < p_256 /\ p256_jsm_ent_n ta e < p_256`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p256_jsm_ent_x`)) (concl th) &&
      (try type_of(fst(dest_forall(concl th))) = `:num`
       with Failure _ -> false))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* The entry e of the table of P for the point P, from the setup. *)

let DMULC_SETUP_PT_TAC =
  FIRST_X_ASSUM(MP_TAC o SPEC `P:(int#int)option` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p256_jsm_ent_x`)) (concl th) &&
      (try type_of(fst(dest_forall(concl th))) = `:(int#int)option`
       with Failure _ -> false))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:num` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The digit of bscalar at position i (label gdigit): a zero digit goes to  *)
(* the loop head; otherwise the scaled entry is added; z = 0 goes to the     *)
(* fallback.                                                                 *)
(* ------------------------------------------------------------------------- *)

let dmulc_gdigit_goal =
  mk_forall(`i:num`,mk_imp(mk_conj(`i <= 256`,dmulc_loop_tm),dmulc_gdigit_tm));;

(* The abbreviation ne of the second product of an entry of G (with F3X2 or
   NF3X2 depending on the case), with its node fact. *)

let DMULC_NE_ABBREV_TAC =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    let try_one fv =
      let t = vsubst [fv,`b:num`]
        `(inverse_mod p_256 (2 EXP 256) * gy * b) MOD p_256` in
      if is_eq c && rhs c = t then
        ABBREV_TAC (mk_eq(`ne:num`,t)) THEN
        SUBGOAL_THEN (vsubst [fv,`b:num`] `&ne = p256_jsm_mul (&gy) (&b)`)
        ASSUME_TAC THENL
         [EXPAND_TAC "ne" THEN REWRITE_TAC[DMULC_MUL_NODE]; ALL_TAC]
      else failwith "DMULC_NE_ABBREV_TAC" in
    try try_one `nf3x2:num` with Failure _ -> try_one `f3x2:num`);;

(* After the second product: the abbreviations, the mixed addition, the
   parity, the zero test and the jumps (after the case split on the sign,
   so in its own tactic). *)

let DMULC_GDIGIT_TAIL_TAC =
  (*** The mixed addition, the parity, the zero test ***)

  X86_STEPS_TAC DMULC_EXEC (26--28) THEN
  ABBREV_TAC `xe = (inverse_mod p_256 (2 EXP 256) * gx * f2) MOD p_256` THEN
  SUBGOAL_THEN `&xe = p256_jsm_mul (&gx) (&f2)` ASSUME_TAC THENL
   [EXPAND_TAC "xe" THEN REWRITE_TAC[DMULC_MUL_NODE]; ALL_TAC] THEN
  DMULC_NE_ABBREV_TAC THEN
  SUBGOAL_THEN `xe < p_256 /\ ne < p_256` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xe"; "ne"] THEN REWRITE_TAC[JSM_MOD_P256_LT];
    ALL_TAC] THEN
  DMULC_RCALL_TAC DMULC_MADD_TH dmulc_madd_ilist THEN
  DMULC_STATE_ABBREV_TAC 30 "'" THEN
  X86_STEPS_TAC DMULC_EXEC [31] THEN
  DMULC_REG_TAC `R13` 31 [DMULC_XOR1] THEN
  DMULC_ZTEST_TAC 31 THEN
  (ASM_CASES_TAC `zs' = 0` THEN DMULC_RIP_TAC 36 [] THENL
   [(*** z = 0: the fallback ***)
    DMULC_JUMP_TAC DMULC_FALLBACK_EXIT [] 36 ALL_TAC;

    (*** to the loop head ***)

    X86_STEPS_TAC DMULC_EXEC [37] THEN DMULC_ZRESTORE_TAC 37 `zs':num` THEN
    REMOVE_THEN "loop" (fun th ->
      DMULC_JUMP_TAC th
       (dmulc_svars @ [`1 - c`; `xs':num`; `ns':num`; `zs':num`; `ls':num`;
                       `gs':num`]) 37
       (REPEAT GEN_TAC THEN STRIP_TAC THEN
        MATCH_MP_TAC DMULC_GADD_MATH THEN
        MAP_EVERY EXISTS_TAC
         [`f2:num`; `f3x2:num`; `nf3x2:num`; `j:num`; `gx:num`; `gy:num`;
          `xs:num`; `ns:num`; `zs:num`; `xe:num`; `ne:num`] THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]))]);;

let DMULC_GDIGIT = prove
 (dmulc_gdigit_goal,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loop")) THEN
  DMULC_INTRO_TAC (dmulc_svars @ dmulc_stvars) THEN ENSURES_INIT_TAC "s0" THEN
  VAL_INT64_TAC `i:num` THEN DMULC_DIGITS_FACTS_TAC 0 `i:num` THEN
  DMULC_DIGIT_BOUNDS_TAC `i:num` THEN
  X86_STEPS_TAC DMULC_EXEC (1--3) THEN
  DMULC_REG_TAC `R14` 3 [DMULC_DIGIT_SX] THEN
  DMULC_RIP_TAC 3 [DMULC_DIGIT_SX; DMULC_ZX32_ZX; DMULC_DIGIT32_ZERO] THEN
  ASM_CASES_TAC `p256_wnaf_digit 10 m i = &0` THEN DMULC_RIP_TAC 3 [] THENL
   [(*** A zero digit: to the loop head ***)
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) &&
         lhand(concl th) = `p256_wnaf_digit 10 m i = &0`
      then STRIP_ASSUME_TAC(MP th (ASSUME `p256_wnaf_digit 10 m i = &0`))
      else NO_TAC) THEN
    REMOVE_THEN "loop" (fun th ->
      DMULC_JUMP_TAC th (dmulc_svars @ [`c:num`] @ dmulc_state_terms 3) 3
       (REPEAT GEN_TAC THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`P:(int#int)option`; `kp:int`] o
          check (fun th -> is_forall(concl th) &&
                   can (find_term ((=) `p256_wnaf_digit 10 m i`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        MATCH_MP_TAC EQ_IMP THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[DMULC_EXP_STEP] THEN INT_ARITH_TAC));
    ALL_TAC] THEN

  (*** A nonzero digit +/-(2j+1): the entry offset and sign ***)

  MP_TAC(SPECL [`10`; `m:num`; `i:num`] DMULC_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_STEPS_TAC DMULC_EXEC (4--12) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DMULC_ZX32_ZX]) THEN
  SUBGOAL_THEN `64 * j < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `j < 256` THEN ARITH_TAC; ALL_TAC] THEN
  DMULC_REG_TAC `RAX` 12 [DMULC_OFFSET32] THEN
  DMULC_REG_TAC `RBX` 12
   [DMULC_OFFSET32; VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
  DMULC_REG_TAC `RBX` 12 [MOD_LT] THEN
  DMULC_REG_TAC `RBP` 12 [DMULC_SIGNFLAG; DMULC_ZX_BITVAL] THEN

  (*** The entry (gx, gy) of the static table ***)

  MP_TAC(SPECL [`word tables:int64`; `16384`;
                `num_of_bytelist
                  p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data`;
                `j:num`; `s12:x86state`] P256_DMUL_READ_TABLE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [UNDISCH_TAC `j < 256` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN STRIP_TAC THEN
  ABBREV_TAC
   `gx = (num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data
          DIV 2 EXP (512 * j)) MOD 2 EXP 256` THEN
  ABBREV_TAC
   `gy = (num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data
          DIV 2 EXP (512 * j + 256)) MOD 2 EXP 256` THEN
  DMULC_GENTRY_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `gx < p_256 /\ gy < p_256` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `represents2_p256 P (a,b)`) (concl th))) THEN
    SIMP_TAC[represents2_p256];
    ALL_TAC] THEN

  (*** x F^2 and 2y (+/- F^3), the sign split before the pointer select ***)

  X86_STEPS_TAC DMULC_EXEC (13--15) THEN DMULC_FCALL_TAC "mul" THEN
  JSM_MONT_DISCH_TAC THEN
  X86_STEPS_TAC DMULC_EXEC (18--23) THEN
  DMULC_REG_TAC `RSI` 23 [DMULC_WORD_ADD_ADD] THEN
  DMULC_REG_TAC `RDX` 23 [VAL_WORD_BITVAL; BITVAL_EQ_0] THEN
  ASM_CASES_TAC `~(p256_wnaf_digit 10 m i < &0 <=> c = 1)` THEN
  DMULC_REG_TAC `RDX` 23 [] THEN
  DMULC_FCALL_TAC "mul" THEN JSM_MONT_DISCH_TAC THEN
  DMULC_GDIGIT_TAIL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The loop head after position i (label loop), by induction on i: for i = 0 *)
(* the end; otherwise position i - 1, with dbltan if both digits are zero,   *)
(* else dbl, then the addition for a nonzero digit of scalar (z = 0 going to *)
(* the fallback) and the digit of bscalar (DMULC_GDIGIT).                    *)
(* ------------------------------------------------------------------------- *)

(* The output of bignum_optneg_p256 on a reduced input is reduced. *)

let DMULC_OPTNEG_LT = prove
 (`!b ne. ne < p_256 ==> (if b then (p_256 - ne) MOD p_256 else ne) < p_256`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[JSM_MOD_P256_LT]);;

let dmulc_loop_goal = mk_forall(`i:num`,mk_imp(`i <= 256`,dmulc_loop_tm));;

let DMULC_LOOP = prove
 (dmulc_loop_goal,
  INDUCT_TAC THENL
   [(*** Position 0 done: the end ***)

    DISCH_TAC THEN DMULC_INTRO_TAC (dmulc_svars @ dmulc_stvars) THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC DMULC_EXEC (1--6) THEN
    DMULC_RCALL_TAC DMULC_END_TH dmulc_end_ilist THEN
    X86_STEPS_TAC DMULC_EXEC (9--16) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:(int#int)option` THEN STRIP_TAC THEN
    MP_TAC(SPEC `P:(int#int)option` DMULC_CYCLIC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `kp:int`) THEN
    REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES;
                WORD_RULE `word(8 * 4):int64 = word 32 /\
                           word(16 * 4):int64 = word 64`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DMULC_FINAL THEN
    MAP_EVERY EXISTS_TAC
     [`f:num`; `kp:int`; `c:num`; `ns:num`; `zs:num`; `ls:num`; `gs:num`] THEN
    ASM_SIMP_TAC[DMULC_NEGM_EQ; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_256];

    (*** Position i + 1 done: position i ***)

    REWRITE_TAC[ADD1] THEN
    POP_ASSUM(fun ih -> DISCH_THEN(fun hle ->
      let hi = MP (ARITH_RULE `i + 1 <= 256 ==> i <= 256`) hle in
      ASSUME_TAC hi THEN ASSUME_TAC hle THEN
      LABEL_TAC "loop" (MP ih hi) THEN
      LABEL_TAC "gdigit" (MP (SPEC `i:num` DMULC_GDIGIT) (CONJ hi (MP ih hi)))))
    THEN
    DMULC_INTRO_TAC (dmulc_svars @ dmulc_stvars) THEN ENSURES_INIT_TAC "s0" THEN
    VAL_INT64_TAC `i + 1` THEN X86_STEPS_TAC DMULC_EXEC (1--2) THEN
    DMULC_REG_TAC `R12` 2 [DMULC_WORD_SUB1] THEN
    DMULC_RIP_TAC 2 [ARITH_RULE `~(i + 1 < 1)`] THEN
    VAL_INT64_TAC `i:num` THEN DMULC_DIGITS_FACTS_TAC 2 `i:num` THEN
    DMULC_DIGIT_BOUNDS_TAC `i:num` THEN
    X86_STEPS_TAC DMULC_EXEC (3--6) THEN
    DMULC_RIP_TAC 6 [DMULC_DIGITS_OR_ZERO] THEN
    ASM_CASES_TAC
     `p256_wnaf_digit 7 n i = &0 /\ p256_wnaf_digit 10 m i = &0` THEN
    DMULC_RIP_TAC 6 [] THENL
     [(*** Both digits zero: the doubling with the tangent ***)

      FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      X86_STEPS_TAC DMULC_EXEC [7] THEN
      DMULC_RCALL_TAC DMULC_DBLTAN_TH dmulc_st_ilist THEN
      DMULC_STATE_ABBREV_TAC 9 "'" THEN
      X86_STEPS_TAC DMULC_EXEC (10--11) THEN
      DMULC_REG_TAC `R13` 11 [DMULC_XOR1] THEN
      REMOVE_THEN "loop" (fun th ->
        DMULC_JUMP_TAC th
         (dmulc_svars @ [`1 - c`; `xs':num`; `ns':num`; `zs':num`;
                         `ls':num`; `gs':num`]) 11
         (REPEAT GEN_TAC THEN STRIP_TAC THEN
          MATCH_MP_TAC DMULC_STEP_DBLTAN THEN
          MAP_EVERY EXISTS_TAC
           [`xs:num`; `ns:num`; `zs:num`; `ls:num`; `gs:num`] THEN
          ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]));
      ALL_TAC] THEN

    (*** Some digit nonzero: the doubling without the tangent ***)

    X86_STEPS_TAC DMULC_EXEC [7] THEN
    DMULC_RCALL_TAC DMULC_DBL_TH dmulc_st_ilist THEN
    DMULC_ABBREVS_TAC 9 [("xs'",560);("ns'",592);("zs'",624)] THEN
    X86_STEPS_TAC DMULC_EXEC (10--13) THEN
    DMULC_REG_TAC `R13` 13 [DMULC_XOR1] THEN
    DMULC_REG_TAC `R14` 13 [DMULC_DIGIT_SX] THEN
    DMULC_RIP_TAC 13 [DMULC_DIGIT_SX; DMULC_ZX32_ZX; DMULC_DIGIT32_ZERO] THEN
    ASM_CASES_TAC `p256_wnaf_digit 7 n i = &0` THEN DMULC_RIP_TAC 13 [] THENL
     [(*** The digit of scalar zero: to the digit of bscalar ***)

      REMOVE_THEN "gdigit" (fun th ->
        DMULC_JUMP_TAC th
         (dmulc_svars @ [`1 - c`; `xs':num`; `ns':num`; `zs':num`] @
          map (dmulc_slot 13) [656;688]) 13
         (SUBGOAL_THEN `~(p256_wnaf_digit 10 m i = &0)` ASSUME_TAC THENL
           [UNDISCH_TAC
             `~(p256_wnaf_digit 7 n i = &0 /\ p256_wnaf_digit 10 m i = &0)` THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
          MATCH_MP_TAC DMULC_STEP_DBL THEN
          MAP_EVERY EXISTS_TAC
           [`xs:num`; `ns:num`; `zs:num`; `ls:num`; `gs:num`] THEN
          ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]));
      ALL_TAC] THEN

    (*** A nonzero digit +/-(2e+1) of scalar: the entry and its sign ***)

    MP_TAC(SPECL [`7`; `n:num`; `i:num`] DMULC_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    X86_STEPS_TAC DMULC_EXEC (14--25) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DMULC_ZX32_ZX]) THEN
    SUBGOAL_THEN `64 * e < 2 EXP 64 /\ e < 256` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `e < 32` THEN ARITH_TAC; ALL_TAC] THEN
    DMULC_REG_TAC `RBX` 25
     [DMULC_OFFSET32; VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
    DMULC_REG_TAC `RBX` 25 [MOD_LT; DMULC_PTAB_ADDR] THEN
    DMULC_REG_TAC `RDX` 25
     [DMULC_OFFSET32; VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
    DMULC_REG_TAC `RDX` 25
     [MOD_LT; DMULC_PTAB_ADDR; DMULC_WORD_ADD_ADD; ADD_ASSOC] THEN
    DMULC_REG_TAC `RDX` 25
     [ARITH_RULE `((400 + x) + 320) + 32 = (720 + x) + 32`] THEN
    DMULC_REG_TAC `RSI` 25
     [DMULC_SIGNFLAG; DMULC_ZX_BITVAL; ARITH_RULE `1 - c <= 1`] THEN
    MP_TAC(SPECL [`word_add stackpointer (word 720):int64`; `s25:x86state`;
                  `ta:num`; `e:num`] JSM_ENT_READ) THEN
    ASM_REWRITE_TAC[DMULC_WORD_ADD_ADD; ADD_ASSOC] THEN STRIP_TAC THEN
    DMULC_PENT_BOUNDS_TAC THEN

    (*** The 2Y of the entry, negated if needed; the addition; the test ***)

    DMULC_FCALL_TAC "optneg" THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP DMULC_OPTNEG_LT o
      check (fun th -> concl th = `p256_jsm_ent_n ta e < p_256`)) THEN
    X86_STEPS_TAC DMULC_EXEC (28--30) THEN
    DMULC_RCALL_TAC DMULC_MADD_TH dmulc_madd_ilist THEN
    DMULC_STATE_ABBREV_TAC 32 "''" THEN
    X86_STEPS_TAC DMULC_EXEC [33] THEN
    DMULC_REG_TAC `R13` 33 [DMULC_XOR1; ARITH_RULE `1 - c <= 1`;
                            ARITH_RULE `c <= 1 ==> 1 - (1 - c) = c`] THEN
    DMULC_ZTEST_TAC 33 THEN
    ASM_CASES_TAC `zs'' = 0` THEN DMULC_RIP_TAC 38 [] THENL
     [DMULC_JUMP_TAC DMULC_FALLBACK_EXIT [] 38 ALL_TAC;
      ALL_TAC] THEN

    (*** To the digit of bscalar ***)

    DMULC_ZRESTORE_TAC 38 `zs'':num` THEN
    REMOVE_THEN "gdigit" (fun th ->
      DMULC_JUMP_TAC th
       (dmulc_svars @ [`c:num`; `xs'':num`; `ns'':num`; `zs'':num`;
                       `ls'':num`; `gs'':num`]) 38
       (REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `p256_jsm_state (p256_jsm_dec(&f))
           (group_zpow p256_group G_256
             ((-- &1) pow (1 - (1 - c)) *
              (&2 * (kp * p256_wnaf_top 7 n (i + 1) +
                     p256_wnaf_top 10 m (i + 1)) +
               kp * p256_wnaf_digit 7 n i)))
           (p256_jsm_dec(&xs''),p256_jsm_dec(&ns''),p256_jsm_dec(&zs''),
            p256_jsm_dec(&ls''),p256_jsm_dec(&gs''))`
        MP_TAC THENL
         [MATCH_MP_TAC DMULC_PADD_MATH THEN
          MAP_EVERY EXISTS_TAC
           [`P:(int#int)option`; `e:num`; `xs':num`; `ns':num`; `zs':num`;
            `p256_jsm_ent_x ta e`; `p256_jsm_ent_n ta e`;
            `word_neg (word (bitval
               (~(p256_wnaf_digit 7 n i < &0 <=> 1 - c = 1)))):int64`] THEN
          ASM_REWRITE_TAC[ARITH_RULE `1 - c <= 1`; DMULC_NEG_BITVAL_EQ_0] THEN
          CONJ_TAC THENL
           [DMULC_SETUP_PT_TAC;
            MATCH_MP_TAC DMULC_STEP_DBL THEN
            MAP_EVERY EXISTS_TAC
             [`xs:num`; `ns:num`; `zs:num`; `ls:num`; `gs:num`] THEN
            ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
          ASM_SIMP_TAC[ARITH_RULE `c <= 1 ==> 1 - (1 - c) = c`] THEN
          SIMP_TAC[p256_jsm_state]]))]);;

(* ------------------------------------------------------------------------- *)
(* The start at the top position t (label found): the state of the entry of *)
(* the digit of scalar if that is nonzero (then to the digit of bscalar at t, *)
(* DMULC_GDIGIT), otherwise of the scaled entry of the digit of bscalar      *)
(* (then to the loop head, DMULC_LOOP). The top digits are positive.        *)
(* ------------------------------------------------------------------------- *)

let dmulc_start_goal = mk_forall(`t:num`,dmulc_start_tm);;

let DMULC_DEC_ONE = JSM_DEC_ONE;;

let DMULC_START = prove
 (dmulc_start_goal,
  GEN_TAC THEN DMULC_INTRO_TAC dmulc_svars THEN ENSURES_INIT_TAC "s0" THEN
  VAL_INT64_TAC `t:num` THEN DMULC_DIGITS_FACTS_TAC 0 `t:num` THEN
  DMULC_DIGIT_BOUNDS_TAC `t:num` THEN
  X86_STEPS_TAC DMULC_EXEC (1--4) THEN
  DMULC_REG_TAC `R14` 4 [DMULC_DIGIT_SX] THEN
  DMULC_RIP_TAC 4 [DMULC_DIGIT_SX; DMULC_ZX32_ZX; DMULC_DIGIT32_ZERO] THEN
  ASM_CASES_TAC `p256_wnaf_digit 7 n t = &0` THEN DMULC_RIP_TAC 4 [] THENL
   [(*** The digit of scalar zero: the digit 2j+1 of bscalar ***)

    SUBGOAL_THEN `&0 < p256_wnaf_digit 10 m t` ASSUME_TAC THENL
     [MATCH_MP_TAC P256_WNAF_TOP_DIGIT_POS THEN ASM_SIMP_TAC[ARITH] THEN
      UNDISCH_TAC
       `~(p256_wnaf_digit 7 n t = &0 /\ p256_wnaf_digit 10 m t = &0)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`10`; `m:num`; `t:num`] DMULC_DIGIT_ODD_CASES) THEN
    ANTS_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL
     [ALL_TAC;
      UNDISCH_TAC `&0 < p256_wnaf_digit 10 m t` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC] THEN
    X86_STEPS_TAC DMULC_EXEC (5--8) THEN
    SUBGOAL_THEN
     `abs(&(2 * j + 1):int) < &32768 /\ j < 256 /\ 64 * j < 2 EXP 64`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LT] THEN
      UNDISCH_TAC `j < 256` THEN ARITH_TAC;
      ALL_TAC] THEN
    DMULC_REG_TAC `R14` 8 [DMULC_DIGIT_SX] THEN
    DMULC_REG_TAC `RAX` 8 [DMULC_DIGIT_SX; DMULC_OFFSET32_POS] THEN
    DMULC_REG_TAC `RBX` 8 [DMULC_DIGIT_SX; DMULC_OFFSET32_POS] THEN
    DMULC_REG_TAC `RBX` 8 [VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
    DMULC_REG_TAC `RBX` 8 [MOD_LT] THEN
    MP_TAC(SPECL [`word tables:int64`; `16384`;
                  `num_of_bytelist
                    p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data`;
                  `j:num`; `s8:x86state`] P256_DMUL_READ_TABLE_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [UNDISCH_TAC `j < 256` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN STRIP_TAC THEN
    ABBREV_TAC
     `gx = (num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data
            DIV 2 EXP (512 * j)) MOD 2 EXP 256` THEN
    ABBREV_TAC
     `gy = (num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_gtable_data
            DIV 2 EXP (512 * j + 256)) MOD 2 EXP 256` THEN
    DMULC_GENTRY_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `gx < p_256 /\ gy < p_256` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (term_match [] `represents2_p256 P (a,b)`) (concl th))) THEN
      SIMP_TAC[represents2_p256];
      ALL_TAC] THEN
    X86_STEPS_TAC DMULC_EXEC (9--11) THEN DMULC_FCALL_TAC "mul" THEN
    JSM_MONT_DISCH_TAC THEN
    X86_STEPS_TAC DMULC_EXEC (14--16) THEN
    DMULC_REG_TAC `RSI` 16 [DMULC_WORD_ADD_ADD] THEN
    DMULC_FCALL_TAC "mul" THEN JSM_MONT_DISCH_TAC THEN
    X86_STEPS_TAC DMULC_EXEC (19--21) THEN
    ABBREV_TAC `xe = (inverse_mod p_256 (2 EXP 256) * gx * f2) MOD p_256` THEN
    SUBGOAL_THEN `p256_jsm_mul (&gx) (&f2) = &xe` ASSUME_TAC THENL
     [EXPAND_TAC "xe" THEN REWRITE_TAC[DMULC_MUL_NODE]; ALL_TAC] THEN
    ABBREV_TAC `ne = (inverse_mod p_256 (2 EXP 256) * gy * f3x2) MOD p_256` THEN
    SUBGOAL_THEN `p256_jsm_mul (&gy) (&f3x2) = &ne` ASSUME_TAC THENL
     [EXPAND_TAC "ne" THEN REWRITE_TAC[DMULC_MUL_NODE]; ALL_TAC] THEN
    SUBGOAL_THEN `xe < p_256 /\ ne < p_256` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["xe"; "ne"] THEN REWRITE_TAC[JSM_MOD_P256_LT];
      ALL_TAC] THEN
    DMULC_RCALL_TAC DMULC_START_TH dmulc_start_ilist THEN
    DMULC_ABBREVS_TAC 23 [("ls'",656);("gs'",688)] THEN
    MP_TAC(SPEC `t:num` DMULC_LOOP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> DMULC_JUMP_TAC th
      (dmulc_svars @ [`0`; `xe:num`; `ne:num`;
       `26959946660873538059280334323183841250350249843923952699046031785985`;
       `ls':num`; `gs':num`]) 23
      (CONJ_TAC THENL
        [REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
       REPEAT GEN_TAC THEN STRIP_TAC THEN
       MATCH_MP_TAC DMULC_START_G_MATH THEN
       MAP_EVERY EXISTS_TAC [`f2:num`; `f3x2:num`; `nf3x2:num`; `j:num`;
                             `gx:num`; `gy:num`] THEN
       ASM_REWRITE_TAC[DMULC_DEC_ONE] THEN ASM_SIMP_TAC[]));

    (*** The digit 2e+1 of scalar ***)

    SUBGOAL_THEN `&0 < p256_wnaf_digit 7 n t` ASSUME_TAC THENL
     [MATCH_MP_TAC P256_WNAF_TOP_DIGIT_POS THEN ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    MP_TAC(SPECL [`7`; `n:num`; `t:num`] DMULC_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THENL
     [ALL_TAC;
      UNDISCH_TAC `&0 < p256_wnaf_digit 7 n t` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC] THEN
    X86_STEPS_TAC DMULC_EXEC (5--9) THEN
    SUBGOAL_THEN `64 * e < 2 EXP 64 /\ e < 256` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `e < 32` THEN ARITH_TAC; ALL_TAC] THEN
    DMULC_REG_TAC `RSI` 9
     [DMULC_OFFSET32_POS; VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
    DMULC_REG_TAC `RSI` 9 [MOD_LT; DMULC_PTAB_ADDR] THEN
    MP_TAC(SPECL [`word_add stackpointer (word 720):int64`; `s9:x86state`;
                  `ta:num`; `e:num`] JSM_ENT_READ) THEN
    ASM_REWRITE_TAC[DMULC_WORD_ADD_ADD; ADD_ASSOC] THEN STRIP_TAC THEN
    DMULC_PENT_BOUNDS_TAC THEN
    DMULC_RCALL_TAC DMULC_START_TH dmulc_start_ilist THEN
    DMULC_ABBREVS_TAC 11 [("ls'",656);("gs'",688)] THEN
    X86_STEPS_TAC DMULC_EXEC [12] THEN
    MP_TAC(SPEC `t:num` DMULC_LOOP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun lth -> MP_TAC(MP (SPEC `t:num` DMULC_GDIGIT)
                                     (CONJ (ASSUME `t <= 256`) lth))) THEN
    DISCH_THEN(fun th -> DMULC_JUMP_TAC th
      (dmulc_svars @ [`0`; `p256_jsm_ent_x ta e`; `p256_jsm_ent_n ta e`;
       `26959946660873538059280334323183841250350249843923952699046031785985`;
       `ls':num`; `gs':num`]) 12
      (CONJ_TAC THENL
        [REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
       REPEAT GEN_TAC THEN STRIP_TAC THEN
       SUBGOAL_THEN
        `p256_jsm_state (p256_jsm_dec(&f))
          (group_zpow p256_group G_256
            ((-- &1) pow 0 *
             (&2 * (kp * p256_wnaf_top 7 n (t + 1) +
                    p256_wnaf_top 10 m (t + 1)) +
              kp * p256_wnaf_digit 7 n t)))
          (p256_jsm_dec(&(p256_jsm_ent_x ta e)),
           p256_jsm_dec(&(p256_jsm_ent_n ta e)),
           p256_jsm_dec(&26959946660873538059280334323183841250350249843923952699046031785985),
           p256_jsm_dec(&ls'),p256_jsm_dec(&gs'))`
       MP_TAC THENL
        [MATCH_MP_TAC DMULC_START_P_MATH THEN
         MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `e:num`] THEN
         ASM_REWRITE_TAC[DMULC_DEC_ONE] THEN DMULC_SETUP_PT_TAC;
         ASM_REWRITE_TAC[] THEN SIMP_TAC[p256_jsm_state]]))]);;

(* ------------------------------------------------------------------------- *)
(* The search for the top position (label top), by induction on j: a        *)
(* nonzero digit at j goes to the start; otherwise j - 1 is searched, and    *)
(* below position 0 (both scalars zero) the fallback is used.                *)
(* ------------------------------------------------------------------------- *)

let dmulc_search_goal = mk_forall(`j:num`,dmulc_search_tm);;

let DMULC_SEARCH_HEAD_TAC jtm =
  DMULC_INTRO_TAC dmulc_svars THEN ENSURES_INIT_TAC "s0" THEN
  VAL_INT64_TAC jtm THEN DMULC_DIGITS_FACTS_TAC 0 jtm THEN
  (if is_numeral jtm then
     RULE_ASSUM_TAC(fun th ->
       if can (find_term ((=) `bytes16`)) (concl th)
       then CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV) th else th)
   else ALL_TAC) THEN
  DMULC_DIGIT_BOUNDS_TAC jtm THEN
  X86_STEPS_TAC DMULC_EXEC (1--4) THEN
  DMULC_RIP_TAC 4 [DMULC_DIGITS_OR_ZERO] THEN
  ASM_CASES_TAC
   (subst [jtm,`j:num`]
     `p256_wnaf_digit 7 n j = &0 /\ p256_wnaf_digit 10 m j = &0`) THEN
  DMULC_RIP_TAC 4 [];;

let DMULC_SEARCH = prove
 (dmulc_search_goal,
  INDUCT_TAC THENL
   [(*** Position 0 ***)

    DMULC_SEARCH_HEAD_TAC `0` THENL
     [X86_STEPS_TAC DMULC_EXEC (5--7) THEN
      DMULC_JUMP_TAC DMULC_FALLBACK_EXIT [] 7 ALL_TAC;
      DMULC_JUMP_TAC (SPEC `0` DMULC_START) dmulc_svars 4 ALL_TAC];

    (*** Position j + 1 ***)

    REWRITE_TAC[ADD1] THEN
    POP_ASSUM(LABEL_TAC "search") THEN
    DMULC_SEARCH_HEAD_TAC `j + 1` THENL
     [X86_STEPS_TAC DMULC_EXEC (5--6) THEN
      DMULC_REG_TAC `R12` 6 [DMULC_WORD_SUB1] THEN
      DMULC_RIP_TAC 6 [ARITH_RULE `1 <= j + 1`] THEN
      SUBGOAL_THEN
       `j <= 256 /\
        (!i. j < i /\ i <= 256
             ==> p256_wnaf_digit 7 n i = &0 /\ p256_wnaf_digit 10 m i = &0)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_CASES_TAC `i = j + 1` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REMOVE_THEN "search" (fun th ->
        DMULC_JUMP_TAC th dmulc_svars 6 ALL_TAC);
      DMULC_JUMP_TAC (SPEC `j + 1` DMULC_START) dmulc_svars 4 ALL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The main code from the entry: the frame, the test of the point at        *)
(* infinity, the table of P at the scale F and F's powers, the recoding of   *)
(* the scalars, then the search (DMULC_SEARCH). The input coordinates are    *)
(* reduced (the table routine needs that; otherwise the specification says  *)
(* nothing and the safety theorem gives the rest).                           *)
(* ------------------------------------------------------------------------- *)

let dmulc_entry_pre =
 "bytes_loaded s (word pc)
    (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables) /\\
  bytes_loaded s (word tables)
    p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\\
  read RIP s = word pc /\\
  read RSP s = word_add stackpointer (word 4872) /\\
  read (memory :> bytes64 (word_add stackpointer (word 4872))) s =
  returnaddress /\\
  C_ARGUMENTS [res; scalar; point; bscalar] s /\\
  read RBX s = rbx0 /\\ read RBP s = rbp0 /\\ read R12 s = r120 /\\
  read R13 s = r130 /\\ read R14 s = r140 /\\ read R15 s = r150 /\\
  bignum_from_memory (scalar,4) s = n /\\
  bignum_from_memory (point,4) s = x /\\
  bignum_from_memory (word_add point (word 32),4) s = y /\\
  bignum_from_memory (word_add point (word 64),4) s = z /\\
  bignum_from_memory (bscalar,4) s = m";;

let dmulc_main_goal =
  dmulc_mk ""
   " /\\ riprel32_within_bounds tables (pc + 43) /\\
     x < p_256 /\\ y < p_256 /\\ z < p_256"
   dmulc_entry_pre;;

let dmulc_inputs_restore =
  [`word_add point (word 64):int64`,`z:num`; `scalar:int64`,`n:num`;
   `bscalar:int64`,`m:num`];;

(* A call of the local recoding routine, the state after the call
   instruction being s(n-1). *)

let DMULC_RECODE16_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] DMULC_RECODE16_CORRECT;;

let DMULC_RECODE16_TAC wtm ktm n =
  X86_SUBROUTINE_SIM_TAC
   (dmul_tmc',P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC,0,dmul_tmc',
    DMULC_RECODE16_TH)
   [`read RDI s`; `read RSI s`; wtm; ktm; `pc:num`; `tables:num`;
    `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] n;;

let DMULC_MAIN = prove
 (dmulc_main_goal,
  MAP_EVERY X_GEN_TAC dmulc_main_vars THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS] THEN
  STRIP_TAC THEN
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN BIGNUM_TERMRANGE_TAC `4` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 256 /\ m < 2 EXP 256` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `256 = 64 * 4`]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DMULC_FB_TABLE_LOADED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DMULC_SPLIT_LOADED) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DMULC_BYTES_LOADED_DATA]) THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes (word_add point (word 64),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes (bscalar,8 * 4)) s0` THEN

  (*** The frame, the table pointer, the test of z ***)

  X86_STEPS_TAC DMULC_EXEC (1--12) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read R15 s12 = a`) o concl)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X86_STEPS_TAC DMULC_EXEC (13--17) THEN DMULC_RIP_TAC 17 [P256_DMUL_OR4_EQ_0] THEN
  DMULC_RESTORE_TAC 17 dmulc_inputs_restore THEN
  (ASM_CASES_TAC `z = 0` THEN DMULC_RIP_TAC 17 [] THENL
    [DMULC_JUMP_TAC DMULC_FALLBACK_EXIT [] 17 ALL_TAC; ALL_TAC]) THEN

  (*** The table of P at the scale f ***)

  X86_STEPS_TAC DMULC_EXEC (18--20) THEN
  DMULC_RCALL_TAC DMULC_TABLE_TH dmulc_table_ilist THEN
  ABBREV_TAC
   `TA = read (memory :> bytes (word_add stackpointer (word 720),2048)) s22` THEN
  ABBREV_TAC
   `f = read (memory :> bytes (word_add stackpointer (word 528),8 * 4)) s22` THEN
  JSM_ENT_FACTS_TAC `word_add stackpointer (word 720):int64` `s22:x86state` THEN
  JSM_TABLE_POST_TAC THEN
  SUBGOAL_THEN `!e. e < 32 ==> p256_jsm_ent_x TA e < p_256 /\
                               p256_jsm_ent_n TA e < p_256`
  ASSUME_TAC THENL
   [CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if can (find_term ((=) `p256_jsm_table`)) (concl th) && is_eq(concl th)
    then ASSUME_TAC(MP (SPECL [`x:num`; `y:num`; `z:num`; `TA:num`; `f:num`]
                              DMULC_TABLE_MATH)
                       (CONJ (ASSUME `~(z = 0)`) th))
    else NO_TAC) THEN

  (*** F^2, F^3, 2 * F^3 and -2 * F^3 ***)

  X86_STEPS_TAC DMULC_EXEC (23--24) THEN DMULC_FCALL_TAC "sqr" THEN
  JSM_MONT_DISCH_TAC THEN
  ABBREV_TAC `f2 = (inverse_mod p_256 (2 EXP 256) * f EXP 2) MOD p_256` THEN
  SUBGOAL_THEN `f2 < p_256` ASSUME_TAC THENL
   [EXPAND_TAC "f2" THEN REWRITE_TAC[JSM_MOD_P256_LT]; ALL_TAC] THEN
  X86_STEPS_TAC DMULC_EXEC (27--29) THEN DMULC_FCALL_TAC "mul" THEN
  JSM_MONT_DISCH_TAC THEN
  ABBREV_TAC `f3 = (inverse_mod p_256 (2 EXP 256) * f2 * f) MOD p_256` THEN
  SUBGOAL_THEN `f3 < p_256` ASSUME_TAC THENL
   [EXPAND_TAC "f3" THEN REWRITE_TAC[JSM_MOD_P256_LT]; ALL_TAC] THEN
  X86_STEPS_TAC DMULC_EXEC (32--34) THEN DMULC_FCALL_TAC "add" THEN
  ABBREV_TAC `f3x2 = (f3 + f3) MOD p_256` THEN
  SUBGOAL_THEN `f3x2 < p_256` ASSUME_TAC THENL
   [EXPAND_TAC "f3x2" THEN REWRITE_TAC[JSM_MOD_P256_LT]; ALL_TAC] THEN
  X86_STEPS_TAC DMULC_EXEC (37--38) THEN DMULC_FCALL_TAC "neg" THEN
  DMULC_ASM_TAC `f3x2 <= p_256 ==> a` [LT_IMP_LE] THEN
  ABBREV_TAC `nf3x2 = (p_256 - f3x2) MOD p_256` THEN
  SUBGOAL_THEN `nf3x2 < p_256` ASSUME_TAC THENL
   [EXPAND_TAC "nf3x2" THEN REWRITE_TAC[JSM_MOD_P256_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p256_jsm_dec(&f2) == p256_jsm_dec(&f) pow 2) (mod &p_256) /\
    (p256_jsm_dec(&f3x2) == &2 * p256_jsm_dec(&f) pow 3) (mod &p_256) /\
    (p256_jsm_dec(&nf3x2) == --(&2 * p256_jsm_dec(&f) pow 3)) (mod &p_256)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&f2 = p256_jsm_sqr(&f) /\ &f3 = p256_jsm_mul (&f2) (&f) /\
      &f3x2 = p256_jsm_add (&f3) (&f3) /\ &nf3x2 = p256_jsm_neg (&f3x2)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC `f:num` DMULC_SQR_NODE) THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`f2:num`; `f:num`] DMULC_MUL_NODE) THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`f3:num`; `f3:num`] DMULC_ADD_NODE) THEN ASM_REWRITE_TAC[];
        MP_TAC(SPEC `f3x2:num` DMULC_NEG_INT) THEN ASM_SIMP_TAC[LT_IMP_LE]];
      ALL_TAC] THEN
    REWRITE_TAC[JSM_DEC_OPS] THEN
    ABBREV_TAC `d = p256_jsm_dec(&f)` THEN
    ABBREV_TAC `a = p256_jsmp_sqr d` THEN
    ABBREV_TAC `b = p256_jsmp_mul a d` THEN
    ABBREV_TAC `c = p256_jsmp_add b b` THEN
    SUBGOAL_THEN `(a == d pow 2) (mod &p_256)` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[DMULC_CONG_SQR]; ALL_TAC] THEN
    SUBGOAL_THEN `(b == d pow 3) (mod &p_256)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`a:int`; `d:int`] DMULC_CONG_MUL) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(a == d pow 2) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `(c == &2 * d pow 3) (mod &p_256)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`b:int`; `b:int`] DMULC_CONG_ADD) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(b == d pow 3) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `c:int` DMULC_CONG_NEG) THEN
    UNDISCH_TAC `(c == &2 * d pow 3) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN

  (*** The scalars copied to 5 words and recoded ***)

  X86_STEPS_TAC DMULC_EXEC (41--61) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3808),8 * 5)) s61 = n`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0];
    ALL_TAC] THEN
  X86_STEPS_TAC DMULC_EXEC (62--65) THEN DMULC_RECODE16_TAC `7` `n:num` 66 THEN
  X86_STEPS_TAC DMULC_EXEC (67--69) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3848),8 * 5)) s69 = m`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0];
    ALL_TAC] THEN
  X86_STEPS_TAC DMULC_EXEC [70] THEN DMULC_RECODE16_TAC `10` `m:num` 71 THEN

  (*** The search from position 256 ***)

  X86_STEPS_TAC DMULC_EXEC [72] THEN
  DMULC_RESTORE_TAC 72 dmulc_inputs_restore THEN
  SUBGOAL_THEN `256 <= 256 /\
                (!i. 256 < i /\ i <= 256
                     ==> p256_wnaf_digit 7 n i = &0 /\
                         p256_wnaf_digit 10 m i = &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP
     (ARITH_RULE `256 < i /\ i <= 256 ==> F`)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DMULC_JUMP_TAC (SPEC `256` DMULC_SEARCH)
   [`TA:num`; `f:num`; `f2:num`; `f3x2:num`; `nf3x2:num`] 72 ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the main code: the lemmas of the chain again, with the   *)
(* event trace in place of the values. Their goals: from the precondition    *)
(* pre with the trace e, the return with the callee-saved registers restored *)
(* and the trace extended by accesses within the regions.                    *)
(* ------------------------------------------------------------------------- *)

let dmulc_ms_frame =
 "bytes_loaded s (word pc)
    (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables) /\\
  read (memory :> bytes(word tables,18000)) s =
  num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\\
  read (memory :> bytes(word tables,4096)) s =
  num_of_bytelist p256_montjscalarmuldouble_VARIABLE_TIME_fb_table_data /\\
  read RSP s = word_add stackpointer (word 400) /\\
  read (memory :> bytes64 (word_add stackpointer (word 400))) s = res /\\
  read (memory :> bytes64 (word_add stackpointer (word 408))) s = scalar /\\
  read (memory :> bytes64 (word_add stackpointer (word 416))) s = point /\\
  read (memory :> bytes64 (word_add stackpointer (word 424))) s = bscalar /\\
  read (memory :> bytes64 (word_add stackpointer (word 4824))) s = rbx0 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4832))) s = rbp0 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4840))) s = r120 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4848))) s = r130 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4856))) s = r140 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4864))) s = r150 /\\
  read (memory :> bytes64 (word_add stackpointer (word 4872))) s =
  returnaddress /\\
  read events s = e";;

let dmulc_ms_setup =
 "read R15 s = word tables /\\
  read (memory :> bytes(word_add stackpointer (word 2768),514)) s =
  p256_wnaf_words 7 n 257 /\\
  read (memory :> bytes(word_add stackpointer (word 3288),514)) s =
  p256_wnaf_words 10 m 257 /\\
  n < 2 EXP 256 /\\ m < 2 EXP 256";;

let dmulc_ms_final =
 "read RIP s = returnaddress /\\
  read RSP s = word_add stackpointer (word 4880) /\\
  read RBX s = rbx0 /\\ read RBP s = rbp0 /\\ read R12 s = r120 /\\
  read R13 s = r130 /\\ read R14 s = r140 /\\ read R15 s = r150 /\\
  (exists e2.
     read events s = APPEND e2 e /\\
     memaccess_inbounds e2
      [scalar,32; point,96; bscalar,32; res,96; stackpointer,4880;
       word tables,18000]
      [res,96; stackpointer,4872])";;

let dmulc_ms_vars =
 "res scalar point bscalar (n:num) (m:num) tables pc stackpointer returnaddress
  rbx0 rbp0 r120 r130 r140 r150";;

let dmulc_ms_main_vars =
  [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`; `n:num`;
   `m:num`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r120:int64`;
   `r130:int64`; `r140:int64`; `r150:int64`];;

(* A goal with extra variables vs (then the trace e), extra hypotheses hyps
   (starting with " /\\ ") and precondition pre. *)

let dmulc_ms_mk vs hyps pre =
  parse_term
   ("!" ^ dmulc_ms_vars ^ " " ^ vs ^ " e.\n" ^ dmulc_hyps ^ hyps ^
    "\n==> ensures x86 (\\s. " ^ pre ^ ")\n (\\s. " ^ dmulc_ms_final ^
    ")\n (" ^ dmulc_cframe ^ ")");;

let DMULC_MS_INTRO_TAC vs =
  MAP_EVERY X_GEN_TAC (dmulc_ms_main_vars @ vs @ [`e:(uarch_event)list`]) THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES];;

(* The trace at state n, from the assumptions. *)

let dmulc_ms_trace n asl =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  rhs(concl(snd(find (fun (_,th) -> let c = concl th in
     is_eq c && lhs c = mk_comb(`read events`,sv)) asl)));;

let DMULC_MS_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P256_DMUL_DISCHARGE_MEMSAFE_TAC;;

(* Jump at state n to the memory-safety lemma th, instantiated with the
   extra terms vs and the trace at state n. *)

let DMULC_MS_JUMP_TAC th vs n (asl,w) =
  let etm = dmulc_ms_trace n asl in
  (MP_TAC(SPECL (dmulc_ms_main_vars @ vs @ [etm]) th) THEN
   REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; BIGNUM_FROM_MEMORY_BYTES;
               ARITH_RULE `1 - c <= 1`; LE_0] THEN
   ASM_REWRITE_TAC[] THEN
   X86_BIGSTEP_TAC DMULC_EXEC ("s"^string_of_int(n+1)) THEN
   (fun (asl,w) ->
      if (try fst(dest_const(fst(strip_comb w))) = "eventually"
          with Failure _ -> false)
      then DMULC_MS_FINISH_TAC (asl,w) else ALL_TAC (asl,w))) (asl,w);;

(* The calls: a routine of the blob or a field operation by its memory-
   safety theorem. *)

let DMULC_MS_RCALL_TAC th args (asl,w) =
  let n = jsm_state_num (asl,w) in
  (X86_STEPS_TAC DMULC_EXEC [n+1] THEN P256_DMUL_NORMALIZE_EVENTS_TAC (n+1) THEN
   X86_SUBROUTINE_SIM_TAC
    (dmul_tmc',DMULC_EXEC,dmul_blob,p256_montjscalarmul_routines_mc,th)
    ([`read events s`] @ args @ dmul_tail dmul_blob) (n+2)) (asl,w);;

let DMULC_MS_MUL = P256_DMUL_MEMSAFE_OF_SAFE JSM_MUL_SAFE_TH;;
let DMULC_MS_SQR = P256_DMUL_MEMSAFE_OF_SAFE JSM_SQR_SAFE_TH;;
let DMULC_MS_ADD = P256_DMUL_MEMSAFE_OF_SAFE JSM_ADD_SAFE_TH;;
let DMULC_MS_NEG = P256_DMUL_MEMSAFE_OF_SAFE JSM_NEG_SAFE_TH;;
let DMULC_MS_OPTNEG = P256_DMUL_MEMSAFE_OF_SAFE JSM_OPTNEG_SAFE_TH;;

let dmulc_ms_callee op =
  match op with
    "mul" -> jsm_rel_mul,bignum_montmul_p256_tmc,DMULC_MS_MUL,3
  | "sqr" -> jsm_rel_sqr,bignum_montsqr_p256_tmc,DMULC_MS_SQR,2
  | "add" -> jsm_rel_add,bignum_add_p256_tmc,DMULC_MS_ADD,3
  | "neg" -> jsm_rel_neg,bignum_neg_p256_tmc,DMULC_MS_NEG,2
  | "optneg" -> jsm_rel_optneg,bignum_optneg_p256_tmc,DMULC_MS_OPTNEG,3
  | _ -> failwith "dmulc_ms_callee";;

let DMULC_MS_FCALL_TAC op (asl,w) =
  let n = jsm_state_num (asl,w) in
  let off,submc,subth,nargs = dmulc_ms_callee op in
  let regs = map dmul_rd (fst(chop_list nargs [`RDI`; `RSI`; `RDX`])) in
  (X86_STEPS_TAC DMULC_EXEC [n+1] THEN P256_DMUL_NORMALIZE_EVENTS_TAC (n+1) THEN
   X86_SUBROUTINE_SIM_TAC
    (dmul_tmc',DMULC_EXEC,dmul_blob + off,submc,subth)
    ([`read events s`] @ regs @ dmul_tail (dmul_blob + off)) (n+2)) (asl,w);;

let DMULC_MS_DBLTAN = P256_DMUL_MEMSAFE_OF_SAFE P256_MONTJSCALARMUL_DBLTAN_SAFE;;
let DMULC_MS_DBL = P256_DMUL_MEMSAFE_OF_SAFE P256_MONTJSCALARMUL_DBL_SAFE;;
let DMULC_MS_MADD = P256_DMUL_MEMSAFE_OF_SAFE P256_MONTJSCALARMUL_MADD_SAFE;;
let DMULC_MS_START = P256_DMUL_MEMSAFE_OF_SAFE P256_MONTJSCALARMUL_START_SAFE;;
let DMULC_MS_END = P256_DMUL_MEMSAFE_OF_SAFE P256_MONTJSCALARMUL_END_SAFE;;
let DMULC_MS_TABLE = P256_DMUL_MEMSAFE_OF_SAFE P256_MONTJSCALARMUL_TABLE_SAFE;;

(* The fallback copy's memory safety with a SIMD-free frame. *)

let DMULC_FB_SAFE_SHARP =
  X86_SIMD_SHARPEN_RULE
   (REWRITE_RULE[P256_DMUL_BYTES_LOADED_DATA] P256_DMUL_FB_STANDARD_SAFE)
   P256_DMUL_NOIBT_SAFE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The fallback exit.                                                        *)
(* ------------------------------------------------------------------------- *)

let dmulc_fbexit_ms_goal =
  dmulc_ms_mk "" "" (dmulc_ms_frame ^ " /\\ read RIP s = word(pc + 949)");;

let DMULC_FALLBACK_EXIT_MS = prove
 (dmulc_fbexit_ms_goal,
  DMULC_MS_INTRO_TAC [] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--12) THEN
  W(fun (asl,w) ->
    MP_TAC(SPECL [dmulc_ms_trace 12 asl; `res:int64`; `scalar:int64`;
                  `point:int64`; `bscalar:int64`; `tables:num`;
                  `pc + 14336`; `word_add stackpointer (word 4872):int64`;
                  `returnaddress:int64`] DMULC_FB_SAFE_SHARP)) THEN
  REWRITE_TAC[fst P256_DMUL_FB_EXEC; ALL; NONOVERLAPPING_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[ARITH_RULE `(pc + 14336) + 27 = pc + 14363`] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  X86_BIGSTEP_TAC P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC "s13" THENL
   [REWRITE_TAC[C_ARGUMENTS] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP DMULC_FB_LOADED);
    DMULC_MS_FINISH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Memory safety: the digit of bscalar and the loop head.                    *)
(* ------------------------------------------------------------------------- *)

let dmulc_ms_loop_tm =
  dmulc_ms_mk "c" " /\\ c <= 1"
   (dmulc_ms_frame ^ " /\\\n" ^ dmulc_ms_setup ^ " /\\\n" ^
    "read RIP s = word(pc + 531) /\\ read R12 s = word i /\\
     read R13 s = word c");;

let dmulc_ms_gdigit_tm =
  dmulc_ms_mk "c" " /\\ c <= 1"
   (dmulc_ms_frame ^ " /\\\n" ^ dmulc_ms_setup ^ " /\\\n" ^
    "read RIP s = word(pc + 731) /\\ read R12 s = word i /\\
     read R13 s = word c");;

(* The zero test of z after an addition, from state n, without its value:
   its words named, the 5 instructions, then the two cases of the jz. *)

let DMULC_MS_ZTEST_TAC n =
  let sv0 = mk_var("s"^string_of_int n,`:x86state`) in
  BIGNUM_LDIGITIZE_TAC "zz_"
   (vsubst [sv0,`s:x86state`]
     `read (memory :> bytes (word_add stackpointer (word 624),8 * 4)) s`) THEN
  X86_STEPS_TAC DMULC_EXEC ((n+1)--(n+5)) THEN
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int(n+5),`:x86state`) in
    let th = snd(find (fun (_,th) -> let c = concl th in
               is_eq c && lhs c = mk_comb(`read RIP`,sv)) asl) in
    let b = lhand(rator(rhs(concl th))) in
    ASM_CASES_TAC b THEN DMULC_RIP_TAC (n+5) []);;

let dmulc_ms_gdigit_goal =
  mk_forall(`i:num`,
    mk_imp(mk_conj(`i <= 256`,dmulc_ms_loop_tm),dmulc_ms_gdigit_tm));;

let DMULC_GDIGIT_MS = prove
 (dmulc_ms_gdigit_goal,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loop")) THEN
  DMULC_MS_INTRO_TAC [`c:num`] THEN ENSURES_INIT_TAC "s0" THEN
  VAL_INT64_TAC `i:num` THEN DMULC_DIGITS_FACTS_TAC 0 `i:num` THEN
  DMULC_DIGIT_BOUNDS_TAC `i:num` THEN
  X86_STEPS_TAC DMULC_EXEC (1--3) THEN
  DMULC_REG_TAC `R14` 3 [DMULC_DIGIT_SX] THEN
  DMULC_RIP_TAC 3 [DMULC_DIGIT_SX; DMULC_ZX32_ZX; DMULC_DIGIT32_ZERO] THEN
  (ASM_CASES_TAC `p256_wnaf_digit 10 m i = &0` THEN DMULC_RIP_TAC 3 [] THENL
    [REMOVE_THEN "loop" (fun th -> DMULC_MS_JUMP_TAC th [`c:num`] 3);
     ALL_TAC]) THEN
  MP_TAC(SPECL [`10`; `m:num`; `i:num`] DMULC_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_STEPS_TAC DMULC_EXEC (4--12) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DMULC_ZX32_ZX]) THEN
  SUBGOAL_THEN `64 * j < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `j < 256` THEN ARITH_TAC; ALL_TAC] THEN
  DMULC_REG_TAC `RAX` 12 [DMULC_OFFSET32] THEN
  DMULC_REG_TAC `RBX` 12
   [DMULC_OFFSET32; VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
  DMULC_REG_TAC `RBX` 12 [MOD_LT] THEN
  DMULC_REG_TAC `RBP` 12 [DMULC_SIGNFLAG; DMULC_ZX_BITVAL] THEN
  X86_STEPS_TAC DMULC_EXEC (13--15) THEN DMULC_MS_FCALL_TAC "mul" THEN
  X86_STEPS_TAC DMULC_EXEC (18--23) THEN
  DMULC_REG_TAC `RSI` 23 [DMULC_WORD_ADD_ADD] THEN
  DMULC_REG_TAC `RDX` 23 [VAL_WORD_BITVAL; BITVAL_EQ_0] THEN
  ASM_CASES_TAC `~(p256_wnaf_digit 10 m i < &0 <=> c = 1)` THEN
  DMULC_REG_TAC `RDX` 23 [] THEN
  DMULC_MS_FCALL_TAC "mul" THEN
  X86_STEPS_TAC DMULC_EXEC (26--28) THEN
  DMULC_MS_RCALL_TAC DMULC_MS_MADD
   [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`] THEN
  X86_STEPS_TAC DMULC_EXEC [31] THEN
  DMULC_REG_TAC `R13` 31 [DMULC_XOR1] THEN
  (DMULC_MS_ZTEST_TAC 31 THENL
    [DMULC_MS_JUMP_TAC DMULC_FALLBACK_EXIT_MS [] 36;
     X86_STEPS_TAC DMULC_EXEC [37] THEN
     REMOVE_THEN "loop" (fun th -> DMULC_MS_JUMP_TAC th [`1 - c`] 37)]));;

(* ------------------------------------------------------------------------- *)
(* Memory safety: the loop head (induction), as DMULC_LOOP.                  *)
(* ------------------------------------------------------------------------- *)

let dmulc_ms_loop_goal =
  mk_forall(`i:num`,mk_imp(`i <= 256`,dmulc_ms_loop_tm));;

let DMULC_LOOP_MS = prove
 (dmulc_ms_loop_goal,
  INDUCT_TAC THENL
   [(*** Position 0 done: the end ***)

    DISCH_TAC THEN DMULC_MS_INTRO_TAC [`c:num`] THEN ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC DMULC_EXEC (1--6) THEN
    DMULC_MS_RCALL_TAC DMULC_MS_END
     [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`; dmul_rd `RCX`] THEN
    X86_STEPS_TAC DMULC_EXEC (9--16) THEN
    DMULC_MS_FINISH_TAC;

    (*** Position i + 1 done: position i ***)

    REWRITE_TAC[ADD1] THEN
    POP_ASSUM(fun ih -> DISCH_THEN(fun hle ->
      let hi = MP (ARITH_RULE `i + 1 <= 256 ==> i <= 256`) hle in
      ASSUME_TAC hi THEN ASSUME_TAC hle THEN
      LABEL_TAC "loop" (MP ih hi) THEN
      LABEL_TAC "gdigit"
       (MP (SPEC `i:num` DMULC_GDIGIT_MS) (CONJ hi (MP ih hi)))))
    THEN
    DMULC_MS_INTRO_TAC [`c:num`] THEN ENSURES_INIT_TAC "s0" THEN
    VAL_INT64_TAC `i + 1` THEN X86_STEPS_TAC DMULC_EXEC (1--2) THEN
    DMULC_REG_TAC `R12` 2 [DMULC_WORD_SUB1] THEN
    DMULC_RIP_TAC 2 [ARITH_RULE `~(i + 1 < 1)`] THEN
    VAL_INT64_TAC `i:num` THEN DMULC_DIGITS_FACTS_TAC 2 `i:num` THEN
    DMULC_DIGIT_BOUNDS_TAC `i:num` THEN
    X86_STEPS_TAC DMULC_EXEC (3--6) THEN
    DMULC_RIP_TAC 6 [DMULC_DIGITS_OR_ZERO] THEN
    (ASM_CASES_TAC
      `p256_wnaf_digit 7 n i = &0 /\ p256_wnaf_digit 10 m i = &0` THEN
     DMULC_RIP_TAC 6 [] THENL
      [(*** Both digits zero: the doubling with the tangent ***)
       FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
       X86_STEPS_TAC DMULC_EXEC [7] THEN
       DMULC_MS_RCALL_TAC DMULC_MS_DBLTAN [dmul_rd `RDI`] THEN
       X86_STEPS_TAC DMULC_EXEC (10--11) THEN
       DMULC_REG_TAC `R13` 11 [DMULC_XOR1] THEN
       REMOVE_THEN "loop" (fun th -> DMULC_MS_JUMP_TAC th [`1 - c`] 11);
       ALL_TAC]) THEN

    (*** Some digit nonzero: the doubling without the tangent ***)

    X86_STEPS_TAC DMULC_EXEC [7] THEN
    DMULC_MS_RCALL_TAC DMULC_MS_DBL [dmul_rd `RDI`] THEN
    X86_STEPS_TAC DMULC_EXEC (10--13) THEN
    DMULC_REG_TAC `R13` 13 [DMULC_XOR1] THEN
    DMULC_REG_TAC `R14` 13 [DMULC_DIGIT_SX] THEN
    DMULC_RIP_TAC 13 [DMULC_DIGIT_SX; DMULC_ZX32_ZX; DMULC_DIGIT32_ZERO] THEN
    (ASM_CASES_TAC `p256_wnaf_digit 7 n i = &0` THEN DMULC_RIP_TAC 13 [] THENL
      [REMOVE_THEN "gdigit" (fun th -> DMULC_MS_JUMP_TAC th [`1 - c`] 13);
       ALL_TAC]) THEN

    (*** A nonzero digit +/-(2e+1) of scalar ***)

    MP_TAC(SPECL [`7`; `n:num`; `i:num`] DMULC_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    X86_STEPS_TAC DMULC_EXEC (14--25) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DMULC_ZX32_ZX]) THEN
    SUBGOAL_THEN `64 * e < 2 EXP 64 /\ e < 256` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `e < 32` THEN ARITH_TAC; ALL_TAC] THEN
    DMULC_REG_TAC `RBX` 25
     [DMULC_OFFSET32; VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
    DMULC_REG_TAC `RBX` 25 [MOD_LT; DMULC_PTAB_ADDR] THEN
    DMULC_REG_TAC `RDX` 25
     [DMULC_OFFSET32; VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
    DMULC_REG_TAC `RDX` 25
     [MOD_LT; DMULC_PTAB_ADDR; DMULC_WORD_ADD_ADD; ADD_ASSOC] THEN
    DMULC_REG_TAC `RDX` 25
     [ARITH_RULE `((400 + x) + 320) + 32 = (720 + x) + 32`] THEN
    DMULC_MS_FCALL_TAC "optneg" THEN
    X86_STEPS_TAC DMULC_EXEC (28--30) THEN
    DMULC_MS_RCALL_TAC DMULC_MS_MADD
     [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`] THEN
    X86_STEPS_TAC DMULC_EXEC [33] THEN
    DMULC_REG_TAC `R13` 33 [DMULC_XOR1; ARITH_RULE `1 - c <= 1`;
                            ARITH_RULE `c <= 1 ==> 1 - (1 - c) = c`] THEN
    DMULC_MS_ZTEST_TAC 33 THENL
     [DMULC_MS_JUMP_TAC DMULC_FALLBACK_EXIT_MS [] 38;
      REMOVE_THEN "gdigit" (fun th -> DMULC_MS_JUMP_TAC th [`c:num`] 38)]]);;

(* ------------------------------------------------------------------------- *)
(* Memory safety: the start and the search, as DMULC_START, DMULC_SEARCH.    *)
(* ------------------------------------------------------------------------- *)

let dmulc_ms_start_tm =
  dmulc_ms_mk ""
   (dmulc_top_hyps "t" ^
    " /\\ ~(p256_wnaf_digit 7 n t = &0 /\\ p256_wnaf_digit 10 m t = &0)")
   (dmulc_ms_frame ^ " /\\\n" ^ dmulc_ms_setup ^ " /\\\n" ^
    "read RIP s = word(pc + 381) /\\ read R12 s = word t");;

let dmulc_ms_search_tm =
  dmulc_ms_mk "" (dmulc_top_hyps "j")
   (dmulc_ms_frame ^ " /\\\n" ^ dmulc_ms_setup ^ " /\\\n" ^
    "read RIP s = word(pc + 348) /\\ read R12 s = word j");;

let DMULC_START_MS = prove
 (mk_forall(`t:num`,dmulc_ms_start_tm),
  GEN_TAC THEN DMULC_MS_INTRO_TAC [] THEN ENSURES_INIT_TAC "s0" THEN
  VAL_INT64_TAC `t:num` THEN DMULC_DIGITS_FACTS_TAC 0 `t:num` THEN
  DMULC_DIGIT_BOUNDS_TAC `t:num` THEN
  X86_STEPS_TAC DMULC_EXEC (1--4) THEN
  DMULC_REG_TAC `R14` 4 [DMULC_DIGIT_SX] THEN
  DMULC_RIP_TAC 4 [DMULC_DIGIT_SX; DMULC_ZX32_ZX; DMULC_DIGIT32_ZERO] THEN
  ASM_CASES_TAC `p256_wnaf_digit 7 n t = &0` THEN DMULC_RIP_TAC 4 [] THENL
   [(*** The digit of scalar zero: the digit 2j+1 of bscalar ***)

    SUBGOAL_THEN `&0 < p256_wnaf_digit 10 m t` ASSUME_TAC THENL
     [MATCH_MP_TAC P256_WNAF_TOP_DIGIT_POS THEN ASM_SIMP_TAC[ARITH] THEN
      UNDISCH_TAC
       `~(p256_wnaf_digit 7 n t = &0 /\ p256_wnaf_digit 10 m t = &0)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`10`; `m:num`; `t:num`] DMULC_DIGIT_ODD_CASES) THEN
    ANTS_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL
     [ALL_TAC;
      UNDISCH_TAC `&0 < p256_wnaf_digit 10 m t` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC] THEN
    X86_STEPS_TAC DMULC_EXEC (5--8) THEN
    SUBGOAL_THEN
     `abs(&(2 * j + 1):int) < &32768 /\ j < 256 /\ 64 * j < 2 EXP 64`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LT] THEN
      UNDISCH_TAC `j < 256` THEN ARITH_TAC;
      ALL_TAC] THEN
    DMULC_REG_TAC `R14` 8 [DMULC_DIGIT_SX] THEN
    DMULC_REG_TAC `RAX` 8 [DMULC_DIGIT_SX; DMULC_OFFSET32_POS] THEN
    DMULC_REG_TAC `RBX` 8 [DMULC_DIGIT_SX; DMULC_OFFSET32_POS] THEN
    DMULC_REG_TAC `RBX` 8 [VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
    DMULC_REG_TAC `RBX` 8 [MOD_LT] THEN
    X86_STEPS_TAC DMULC_EXEC (9--11) THEN DMULC_MS_FCALL_TAC "mul" THEN
    X86_STEPS_TAC DMULC_EXEC (14--16) THEN
    DMULC_REG_TAC `RSI` 16 [DMULC_WORD_ADD_ADD] THEN
    DMULC_MS_FCALL_TAC "mul" THEN
    X86_STEPS_TAC DMULC_EXEC (19--21) THEN
    DMULC_MS_RCALL_TAC DMULC_MS_START
     [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`] THEN
    MP_TAC(SPEC `t:num` DMULC_LOOP_MS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> DMULC_MS_JUMP_TAC th [`0`] 23);

    (*** The digit 2e+1 of scalar ***)

    SUBGOAL_THEN `&0 < p256_wnaf_digit 7 n t` ASSUME_TAC THENL
     [MATCH_MP_TAC P256_WNAF_TOP_DIGIT_POS THEN ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    MP_TAC(SPECL [`7`; `n:num`; `t:num`] DMULC_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THENL
     [ALL_TAC;
      UNDISCH_TAC `&0 < p256_wnaf_digit 7 n t` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC] THEN
    X86_STEPS_TAC DMULC_EXEC (5--9) THEN
    SUBGOAL_THEN `64 * e < 2 EXP 64 /\ e < 256` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `e < 32` THEN ARITH_TAC; ALL_TAC] THEN
    DMULC_REG_TAC `RSI` 9
     [DMULC_OFFSET32_POS; VAL_WORD; DIMINDEX_64; MULT_CLAUSES] THEN
    DMULC_REG_TAC `RSI` 9 [MOD_LT; DMULC_PTAB_ADDR] THEN
    DMULC_MS_RCALL_TAC DMULC_MS_START
     [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`] THEN
    X86_STEPS_TAC DMULC_EXEC [12] THEN
    MP_TAC(SPEC `t:num` DMULC_LOOP_MS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun lth -> MP_TAC(MP (SPEC `t:num` DMULC_GDIGIT_MS)
                                     (CONJ (ASSUME `t <= 256`) lth))) THEN
    DISCH_THEN(fun th -> DMULC_MS_JUMP_TAC th [`0`] 12)]);;

let DMULC_MS_SEARCH_HEAD_TAC jtm =
  DMULC_MS_INTRO_TAC [] THEN ENSURES_INIT_TAC "s0" THEN
  VAL_INT64_TAC jtm THEN DMULC_DIGITS_FACTS_TAC 0 jtm THEN
  (if is_numeral jtm then
     RULE_ASSUM_TAC(fun th ->
       if can (find_term ((=) `bytes16`)) (concl th)
       then CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV) th else th)
   else ALL_TAC) THEN
  DMULC_DIGIT_BOUNDS_TAC jtm THEN
  X86_STEPS_TAC DMULC_EXEC (1--4) THEN
  DMULC_RIP_TAC 4 [DMULC_DIGITS_OR_ZERO] THEN
  ASM_CASES_TAC
   (subst [jtm,`j:num`]
     `p256_wnaf_digit 7 n j = &0 /\ p256_wnaf_digit 10 m j = &0`) THEN
  DMULC_RIP_TAC 4 [];;

let DMULC_SEARCH_MS = prove
 (mk_forall(`j:num`,dmulc_ms_search_tm),
  INDUCT_TAC THENL
   [(*** Position 0 ***)

    DMULC_MS_SEARCH_HEAD_TAC `0` THENL
     [X86_STEPS_TAC DMULC_EXEC (5--7) THEN
      DMULC_MS_JUMP_TAC DMULC_FALLBACK_EXIT_MS [] 7;
      DMULC_MS_JUMP_TAC (SPEC `0` DMULC_START_MS) [] 4];

    (*** Position j + 1 ***)

    REWRITE_TAC[ADD1] THEN
    POP_ASSUM(LABEL_TAC "search") THEN
    DMULC_MS_SEARCH_HEAD_TAC `j + 1` THENL
     [X86_STEPS_TAC DMULC_EXEC (5--6) THEN
      DMULC_REG_TAC `R12` 6 [DMULC_WORD_SUB1] THEN
      DMULC_RIP_TAC 6 [ARITH_RULE `1 <= j + 1`] THEN
      SUBGOAL_THEN
       `j <= 256 /\
        (!i. j < i /\ i <= 256
             ==> p256_wnaf_digit 7 n i = &0 /\ p256_wnaf_digit 10 m i = &0)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_CASES_TAC `i = j + 1` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REMOVE_THEN "search" (fun th -> DMULC_MS_JUMP_TAC th [] 6);
      DMULC_MS_JUMP_TAC (SPEC `j + 1` DMULC_START_MS) [] 4]]);;

(* ------------------------------------------------------------------------- *)
(* Memory safety: the main code from the entry, as DMULC_MAIN.               *)
(* ------------------------------------------------------------------------- *)

let dmulc_ms_entry_pre =
 "bytes_loaded s (word pc)
    (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables) /\\
  bytes_loaded s (word tables)
    p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\\
  read RIP s = word pc /\\
  read RSP s = word_add stackpointer (word 4872) /\\
  read (memory :> bytes64 (word_add stackpointer (word 4872))) s =
  returnaddress /\\
  C_ARGUMENTS [res; scalar; point; bscalar] s /\\
  read RBX s = rbx0 /\\ read RBP s = rbp0 /\\ read R12 s = r120 /\\
  read R13 s = r130 /\\ read R14 s = r140 /\\ read R15 s = r150 /\\
  read events s = e";;

let dmulc_ms_main_goal =
  parse_term
   ("!res scalar point bscalar tables pc stackpointer returnaddress
      rbx0 rbp0 r120 r130 r140 r150 e.\n" ^
    dmulc_hyps ^ " /\\ riprel32_within_bounds tables (pc + 43)" ^
    "\n==> ensures x86 (\\s. " ^ dmulc_ms_entry_pre ^ ")\n (\\s. " ^
    dmulc_ms_final ^ ")\n (" ^ dmulc_cframe ^ ")");;

let DMULC_RECODE16_MS_TH =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] DMULC_RECODE16_MEMSAFE;;

let DMULC_RECODE16_MS_TAC wtm ktm n =
  P256_DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN
  X86_SUBROUTINE_SIM_TAC
   (dmul_tmc',P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC,0,dmul_tmc',
    DMULC_RECODE16_MS_TH)
   [`read RDI s`; `read RSI s`; wtm; ktm; `pc:num`; `tables:num`;
    `read RSP s`; `read (memory :> bytes64(read RSP s)) s`;
    `read events s`] n;;

let DMULC_MAIN_MS = prove
 (dmulc_ms_main_goal,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `tables:num`; `pc:num`; `stackpointer:int64`; `returnaddress:int64`;
    `rbx0:int64`; `rbp0:int64`; `r120:int64`; `r130:int64`; `r140:int64`;
    `r150:int64`; `e:(uarch_event)list`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS] THEN
  STRIP_TAC THEN
  GHOST_INTRO_TAC `n:num` `bignum_from_memory (scalar,4)` THEN
  GHOST_INTRO_TAC `m:num` `bignum_from_memory (bscalar,4)` THEN
  GHOST_INTRO_TAC `z:num` `bignum_from_memory (word_add point (word 64),4)` THEN
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN BIGNUM_TERMRANGE_TAC `4` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 256 /\ m < 2 EXP 256` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `256 = 64 * 4`]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DMULC_FB_TABLE_LOADED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DMULC_SPLIT_LOADED) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DMULC_BYTES_LOADED_DATA]) THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes (word_add point (word 64),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes (bscalar,8 * 4)) s0` THEN

  (*** The frame, the table pointer, the test of z ***)

  X86_STEPS_TAC DMULC_EXEC (1--12) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read R15 s12 = a`) o concl)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X86_STEPS_TAC DMULC_EXEC (13--17) THEN DMULC_RIP_TAC 17 [P256_DMUL_OR4_EQ_0] THEN
  (ASM_CASES_TAC `z = 0` THEN DMULC_RIP_TAC 17 [] THENL
    [DMULC_MS_JUMP_TAC DMULC_FALLBACK_EXIT_MS [] 17; ALL_TAC]) THEN

  (*** The table of P, F^2, F^3, 2 * F^3, -2 * F^3 ***)

  X86_STEPS_TAC DMULC_EXEC (18--20) THEN
  DMULC_MS_RCALL_TAC DMULC_MS_TABLE
   [dmul_rd `RDI`; dmul_rd `RSI`; dmul_rd `RDX`] THEN
  X86_STEPS_TAC DMULC_EXEC (23--24) THEN DMULC_MS_FCALL_TAC "sqr" THEN
  X86_STEPS_TAC DMULC_EXEC (27--29) THEN DMULC_MS_FCALL_TAC "mul" THEN
  X86_STEPS_TAC DMULC_EXEC (32--34) THEN DMULC_MS_FCALL_TAC "add" THEN
  X86_STEPS_TAC DMULC_EXEC (37--38) THEN DMULC_MS_FCALL_TAC "neg" THEN

  (*** The scalars copied to 5 words and recoded ***)

  X86_STEPS_TAC DMULC_EXEC (41--61) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3808),8 * 5)) s61 = n`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0];
    ALL_TAC] THEN
  X86_STEPS_TAC DMULC_EXEC (62--65) THEN DMULC_RECODE16_MS_TAC `7` `n:num` 66 THEN
  X86_STEPS_TAC DMULC_EXEC (67--69) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3848),8 * 5)) s69 = m`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0];
    ALL_TAC] THEN
  X86_STEPS_TAC DMULC_EXEC [70] THEN DMULC_RECODE16_MS_TAC `10` `m:num` 71 THEN

  (*** The search from position 256 ***)

  X86_STEPS_TAC DMULC_EXEC [72] THEN
  SUBGOAL_THEN `256 <= 256 /\
                (!i. 256 < i /\ i <= 256
                     ==> p256_wnaf_digit 7 n i = &0 /\
                         p256_wnaf_digit 10 m i = &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP
     (ARITH_RULE `256 < i /\ i <= 256 ==> F`)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DMULC_MS_JUMP_TAC (SPEC `256` DMULC_SEARCH_MS) [] 72);;

(* ------------------------------------------------------------------------- *)
(* The main code for all inputs: with the input coordinates reduced, by      *)
(* DMULC_MAIN; otherwise the implication of the postcondition holds          *)
(* trivially (represents_p256 includes the bounds) and the memory-safety     *)
(* lemma DMULC_MAIN_MS gives the return and the frame.                       *)
(* ------------------------------------------------------------------------- *)

let dmulc_main_all_goal =
  dmulc_mk "" " /\\ riprel32_within_bounds tables (pc + 43)" dmulc_entry_pre;;

let DMULC_MAIN_ALL = prove
 (dmulc_main_all_goal,
  MAP_EVERY X_GEN_TAC dmulc_main_vars THEN
  ASM_CASES_TAC `x < p_256 /\ y < p_256 /\ z < p_256` THENL
   [DISCH_TAC THEN MATCH_MP_TAC DMULC_MAIN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!P. ~(represents_p256 P (x,y,z))` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[represents_p256] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  GHOST_INTRO_TAC `e0:(uarch_event)list` `read events` THEN
  MP_TAC(SPECL
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `tables:num`; `pc:num`; `stackpointer:int64`; `returnaddress:int64`;
    `rbx0:int64`; `rbp0:int64`; `r120:int64`; `r130:int64`; `r140:int64`;
    `r150:int64`; `e0:(uarch_event)list`] DMULC_MAIN_MS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> JSM_ENSURES_WEAKEN_TAC th) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the standard ABI version.                                  *)
(* ------------------------------------------------------------------------- *)

(* The subroutine form of DMULC_MAIN_ALL: the callee-saved registers are
   preserved, the frame is subsumed. *)

let DMULC_NOIBT_TAC =
  REWRITE_TAC[FORALL_PAIR_THM;
              fst P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`; `n:num`;
    `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4872 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_PRESERVED_TAC "rbp_init" `RBP` THEN
  ENSURES_PRESERVED_TAC "r12_init" `R12` THEN
  ENSURES_PRESERVED_TAC "r13_init" `R13` THEN
  ENSURES_PRESERVED_TAC "r14_init" `R14` THEN
  ENSURES_PRESERVED_TAC "r15_init" `R15` THEN
  MP_TAC(SPECL
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`; `n:num`;
    `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`; `returnaddress:int64`; `rbx_init:int64`;
    `rbp_init:int64`; `r12_init:int64`; `r13_init:int64`; `r14_init:int64`;
    `r15_init:int64`] DMULC_MAIN_ALL) THEN
  ASM_REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (rand(concl th)) THEN CONJ_TAC THENL
     [SUBSUMED_MAYCHANGE_TAC;
      MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
      MAP_EVERY EXISTS_TAC
       [rand(rator(rator(concl th))); rand(rator(concl th))] THEN
      REWRITE_TAC[th]]) THEN
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bignum_triple_from_memory; PAIR_EQ;
              WORD_RULE `word(8 * 4):int64 = word 32 /\
                         word(16 * 4):int64 = word 64`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[];;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_SUBROUTINE_CORRECT =
 time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x2b) /\
    riprel32_within_bounds tables (pc + 0x381b) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4872),4872))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables));
         (word tables,18000); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables));
         (word_sub stackpointer (word 4872),4880)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,4) s = n /\
              bignum_triple_from_memory (point,4) s = xyz /\
              bignum_from_memory (bscalar,4) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p256_group /\ represents_p256 P xyz
                  ==> represents_p256
                       (group_mul p256_group (group_pow p256_group P n)
                                             (group_pow p256_group G_256 m))
                       (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 4872),4872)])`,
  DMULC_NOIBT_TAC);;

(* Bridge equation relating the IBT mc to the trimmed mc, for ADD_IBT_RULE
   on these relocatable (pc- and table-parametrized) mcs. *)

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_MC_BRIDGE = prove
 (`!pc tables.
     p256_montjscalarmuldouble_VARIABLE_TIME_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p256_montjscalarmuldouble_VARIABLE_TIME_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_montjscalarmuldouble_VARIABLE_TIME_mc;
              p256_montjscalarmuldouble_VARIABLE_TIME_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &43:int = &pc + &47 /\
                         (&pc + &4) + &14363:int = &pc + &14367`]);;

let LENGTH_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_MC = prove
 (`!pc tables.
     LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_mc pc tables) =
     0x813a`,
  REWRITE_TAC[P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_MC_BRIDGE;
              LENGTH_APPEND; LENGTH;
              fst P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC] THEN
  ARITH_TAC);;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_SUBROUTINE_CORRECT = time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x2f) /\
    riprel32_within_bounds tables (pc + 0x381f) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4872),4872))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_mc pc tables));
         (word tables,18000); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_mc pc tables));
         (word_sub stackpointer (word 4872),4880)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,4) s = n /\
              bignum_triple_from_memory (point,4) s = xyz /\
              bignum_from_memory (bscalar,4) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p256_group /\ represents_p256 P xyz
                  ==> represents_p256
                       (group_mul p256_group (group_pow p256_group P n)
                                             (group_pow p256_group G_256 m))
                       (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 4872),4872)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_MC_BRIDGE)
    (REWRITE_RULE[fst P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC]
      P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

(* The Windows entry prepends an ABI dispatcher to the standard ABI body:
   it saves rdi and rsi, moves the arguments and calls the standard code
   (which uses no SIMD registers), which follows after padding at offset 64
   of the trimmed code (so at the same offset mod 64 as in the standard
   version). *)

let dmul_windows_prefix = [
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x57;                    (* PUSH (% rdi) *)
  0x56;                    (* PUSH (% rsi) *)
  0x48; 0x89; 0xcf;        (* MOV (% rdi) (% rcx) *)
  0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
  0x4c; 0x89; 0xc2;        (* MOV (% rdx) (% r8) *)
  0x4c; 0x89; 0xc9;        (* MOV (% rcx) (% r9) *)
  0xe8; 0x2d; 0x00; 0x00; 0x00;
                           (* CALL (Imm32 (word 45)) *)
  0x5e;                    (* POP (% rsi) *)
  0x5f;                    (* POP (% rdi) *)
  0xc3;                    (* RET *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x44; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%%% (rax,0,rax))) *)
  0x90;                    (* NOP *)
  0x90;                    (* NOP *)
  0x90;                    (* NOP *)
  0x90                     (* NOP *)
];;

let p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc,_ =
  define_assert_relocs_from_elf ~map_symbol_name:dmul_symbol_name
    "p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc"
    "x86/p256/p256_montjscalarmuldouble_VARIABLE_TIME.obj"
    (fun b ADDR -> p256_montjscalarmuldouble_VARIABLE_TIME_body
       dmul_windows_prefix b ADDR);;

let p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc =
  define_trimmed "p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc"
                 p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc;;

let WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC =
  X86_MK_EXEC_RULE p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc;;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_WINDOWS_SUBROUTINE_CORRECT =
 time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x6b) /\
    riprel32_within_bounds tables (pc + 0x385b) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4896),4896))
        [(word pc,
          LENGTH
           (p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc
              pc tables));
         (word tables,18000); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH
           (p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc
              pc tables));
         (word_sub stackpointer (word 4896),4904)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc
                   pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,4) s = n /\
              bignum_triple_from_memory (point,4) s = xyz /\
              bignum_from_memory (bscalar,4) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p256_group /\ represents_p256 P xyz
                  ==> represents_p256
                       (group_mul p256_group (group_pow p256_group P n)
                                             (group_pow p256_group G_256 m))
                       (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 4896),4896)])`,
  let baseth =
    X86_SIMD_SHARPEN_RULE
     P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_SUBROUTINE_CORRECT
     DMULC_NOIBT_TAC in
  let subth =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
     (REWRITE_RULE[bignum_triple_from_memory; DMULC_BYTES_LOADED_DATA]
       baseth) in
  REWRITE_TAC[DMULC_BYTES_LOADED_DATA;
              fst WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC] THEN
  REPLICATE_TAC 9 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 4896 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC[bignum_triple_from_memory; WORD_RULE
    `word(8 * 4) = word 32 /\ word(16 * 4) = word 64`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  UNDISCH_THEN `read RSP s0 = word_add stackpointer (word 4896)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  RULE_ASSUM_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  X86_STEPS_TAC WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--7) THEN
  X86_SUBROUTINE_SIM_TAC
   (p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc,
    WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    64,p256_montjscalarmuldouble_VARIABLE_TIME_tmc,subth)
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
    `read(memory :> bytes(read RSI s,8 * 4)) s`;
    `read(memory :> bytes(read RDX s,8 * 4)) s,
     read(memory :> bytes(word_add (read RDX s) (word 32),8 * 4)) s,
     read(memory :> bytes(word_add (read RDX s) (word 64),8 * 4)) s`;
    `read(memory :> bytes(read RCX s,8 * 4)) s`;
    `tables:num`; `pc + 64`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 8 THEN
  X86_STEPS_TAC WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC (9--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_MC_BRIDGE = prove
 (`!pc tables.
     p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc (pc + 4)
               tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc;
              p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc;
              APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &107:int = &pc + &111 /\
                         (&pc + &4) + &14427:int = &pc + &14431`]);;

let LENGTH_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH
      (p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc pc tables) =
     0x817a`,
  REWRITE_TAC[P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_MC_BRIDGE;
              LENGTH_APPEND; LENGTH;
              fst
              WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC] THEN
  ARITH_TAC);;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_SUBROUTINE_CORRECT =
 time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x6f) /\
    riprel32_within_bounds tables (pc + 0x385f) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4896),4896))
        [(word pc,
          LENGTH
           (p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc
              pc tables));
         (word tables,18000); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH
           (p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc
              pc tables));
         (word_sub stackpointer (word 4896),4904)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc
                   pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,4) s = n /\
              bignum_triple_from_memory (point,4) s = xyz /\
              bignum_from_memory (bscalar,4) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p256_group /\ represents_p256 P xyz
                  ==> represents_p256
                       (group_mul p256_group (group_pow p256_group P n)
                                             (group_pow p256_group G_256 m))
                       (bignum_triple_from_memory(res,4) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 4896),4896)])`,
  REWRITE_TAC
   [LENGTH_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:
      (Some P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC]
  P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_WINDOWS_SUBROUTINE_CORRECT)
   ));;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the standard ABI version.                                *)
(* ------------------------------------------------------------------------- *)

let DMULC_NOIBT_SAFE_TAC =
  REWRITE_TAC[fst P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC] THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4872 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_PRESERVED_TAC "rbp_init" `RBP` THEN
  ENSURES_PRESERVED_TAC "r12_init" `R12` THEN
  ENSURES_PRESERVED_TAC "r13_init" `R13` THEN
  ENSURES_PRESERVED_TAC "r14_init" `R14` THEN
  ENSURES_PRESERVED_TAC "r15_init" `R15` THEN
  MP_TAC(SPECL
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `tables:num`; `pc:num`; `stackpointer:int64`; `returnaddress:int64`;
    `rbx_init:int64`; `rbp_init:int64`; `r12_init:int64`; `r13_init:int64`;
    `r14_init:int64`; `r15_init:int64`; `e:(uarch_event)list`]
   DMULC_MAIN_MS) THEN
  ASM_REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (rand(concl th)) THEN CONJ_TAC THENL
     [SUBSUMED_MAYCHANGE_TAC;
      MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
      MAP_EVERY EXISTS_TAC
       [rand(rator(rator(concl th))); rand(rator(concl th))] THEN
      REWRITE_TAC[th]]) THEN
  CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `e2:(uarch_event)list` THEN ASM_REWRITE_TAC[];;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_SUBROUTINE_SAFE =
 time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x2b) /\
    riprel32_within_bounds tables (pc + 0x381b) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4872),4872))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables));
         (word tables,18000); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables));
         (word_sub stackpointer (word 4872),4880)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,32; point,96; bscalar,32; res,96;
                   word_sub stackpointer (word 4872),4880; word tables,18000]
                  [res,96; word_sub stackpointer (word 4872),4872])
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 4872),4872)])`,
  DMULC_NOIBT_SAFE_TAC);;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_SUBROUTINE_SAFE = time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x2f) /\
    riprel32_within_bounds tables (pc + 0x381f) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4872),4872))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_mc pc tables));
         (word tables,18000); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH (p256_montjscalarmuldouble_VARIABLE_TIME_mc pc tables));
         (word_sub stackpointer (word 4872),4880)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,32; point,96; bscalar,32; res,96;
                   word_sub stackpointer (word 4872),4880; word tables,18000]
                  [res,96; word_sub stackpointer (word 4872),4872])
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 4872),4872)])`,
  REWRITE_TAC[LENGTH_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_MC_BRIDGE)
    (REWRITE_RULE[fst P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC]
      P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_SUBROUTINE_SAFE)));;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the Windows ABI version, by stepping the wrapper by hand *)
(* around the standard ABI subroutine theorem, applied to the trace after    *)
(* the saves of rdi and rsi and the call.                                    *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_WINDOWS_SUBROUTINE_SAFE =
 time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x6b) /\
    riprel32_within_bounds tables (pc + 0x385b) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4896),4896))
        [(word pc,
          LENGTH
           (p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc
              pc tables));
         (word tables,18000); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH
           (p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc
              pc tables));
         (word_sub stackpointer (word 4896),4904)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc
                   pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,32; point,96; bscalar,32; res,96;
                   word_sub stackpointer (word 4896),4904; word tables,18000]
                  [res,96; word_sub stackpointer (word 4896),4896])
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 4896),4896)])`,
  let subth =
    REWRITE_RULE[DMULC_BYTES_LOADED_DATA]
     (X86_SIMD_SHARPEN_RULE
       P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_SUBROUTINE_SAFE
       DMULC_NOIBT_SAFE_TAC) in
  REWRITE_TAC[DMULC_BYTES_LOADED_DATA;
              fst WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC] THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4896 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL] THEN
  REWRITE_TAC[WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--7) THEN
  P256_DMUL_SPEC_EVENTS_TAC 7 subth
   [`read RDI s7`; `read RSI s7`; `read RDX s7`; `read RCX s7`;
    `tables:num`; `pc + 64`; `read RSP s7`;
    `read (memory :> bytes64 (read RSP s7)) s7`] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; NONOVERLAPPING_CLAUSES; ALL] THEN
  TRY(ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ADD_ADD_CONV) THEN
    REWRITE_TAC[LENGTH_APPEND;
                fst P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM ACCEPT_TAC) THEN
    NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV RIP_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  X86_BIGSTEP_TAC WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC "s8" THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE
        p256_montjscalarmuldouble_VARIABLE_TIME_windows_tmc
        p256_montjscalarmuldouble_VARIABLE_TIME_tmc 64));
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN
  X86_STEPS_TAC WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC (9--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P256_DMUL_DISCHARGE_MEMSAFE_TAC);;

let P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_SUBROUTINE_SAFE =
 time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x6f) /\
    riprel32_within_bounds tables (pc + 0x385f) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4896),4896))
        [(word pc,
          LENGTH
           (p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc
              pc tables));
         (word tables,18000); (scalar,32); (point,96); (bscalar,32)] /\
    ALL (nonoverlapping (res,96))
        [(word pc,
          LENGTH
           (p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc
              pc tables));
         (word_sub stackpointer (word 4896),4904)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p256_montjscalarmuldouble_VARIABLE_TIME_windows_mc
                   pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p256_montjscalarmuldouble_VARIABLE_TIME_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,32; point,96; bscalar,32; res,96;
                   word_sub stackpointer (word 4896),4904; word tables,18000]
                  [res,96; word_sub stackpointer (word 4896),4896])
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,96);
                     memory :>
                     bytes(word_sub stackpointer (word 4896),4896)])`,
  REWRITE_TAC
   [LENGTH_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:
      (Some P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_EXEC]
   P256_MONTJSCALARMULDOUBLE_VARIABLE_TIME_NOIBT_WINDOWS_SUBROUTINE_SAFE)
   ));;
