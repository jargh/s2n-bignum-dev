(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Reduction modulo n_448, the order of the edwards448 basepoint.          *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/curve448/bignum_mod_n448.o";;
 ****)

let bignum_mod_n448_mc =
  define_assert_from_elf "bignum_mod_n448_mc" "x86/curve448/bignum_mod_n448.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x08;  (* SUB (% rsp) (Imm8 (word 8)) *)
  0x48; 0x83; 0xfe; 0x07;  (* CMP (% rsi) (Imm8 (word 7)) *)
  0x0f; 0x82; 0x0d; 0x02; 0x00; 0x00;
                           (* JB (Imm32 (word 525)) *)
  0x48; 0x83; 0xee; 0x07;  (* SUB (% rsi) (Imm8 (word 7)) *)
  0x4c; 0x8b; 0x74; 0xf2; 0x30;
                           (* MOV (% r14) (Memop Quadword (%%%% (rdx,3,rsi,&48))) *)
  0x4c; 0x8b; 0x6c; 0xf2; 0x28;
                           (* MOV (% r13) (Memop Quadword (%%%% (rdx,3,rsi,&40))) *)
  0x4c; 0x8b; 0x64; 0xf2; 0x20;
                           (* MOV (% r12) (Memop Quadword (%%%% (rdx,3,rsi,&32))) *)
  0x4c; 0x8b; 0x5c; 0xf2; 0x18;
                           (* MOV (% r11) (Memop Quadword (%%%% (rdx,3,rsi,&24))) *)
  0x4c; 0x8b; 0x54; 0xf2; 0x10;
                           (* MOV (% r10) (Memop Quadword (%%%% (rdx,3,rsi,&16))) *)
  0x4c; 0x8b; 0x4c; 0xf2; 0x08;
                           (* MOV (% r9) (Memop Quadword (%%%% (rdx,3,rsi,&8))) *)
  0x4c; 0x8b; 0x04; 0xf2;  (* MOV (% r8) (Memop Quadword (%%% (rdx,3,rsi))) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x89; 0x3c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rdi) *)
  0x48; 0x85; 0xf6;        (* TEST (% rsi) (% rsi) *)
  0x0f; 0x84; 0xd3; 0x00; 0x00; 0x00;
                           (* JE (Imm32 (word 211)) *)
  0x48; 0xb8; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rax) (Imm64 (word 8222717178795715636)) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x49; 0x89; 0xc7;        (* MOV (% r15) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0xb8; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rax) (Imm64 (word 8812689281721680555)) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x48; 0xb8; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rax) (Imm64 (word 17205037938319500735)) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x48; 0x89; 0xd7;        (* MOV (% rdi) (% rdx) *)
  0x48; 0xb8; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8805380184)) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x83; 0xd2; 0x00;  (* ADC (% rdx) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x7c; 0xf1; 0xf8;
                           (* ADD (% r15) (Memop Quadword (%%%% (rcx,3,rsi,-- &8))) *)
  0x49; 0x11; 0xd8;        (* ADC (% r8) (% rbx) *)
  0x49; 0x11; 0xe9;        (* ADC (% r9) (% rbp) *)
  0x49; 0x11; 0xfa;        (* ADC (% r10) (% rdi) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0xbb; 0x34; 0xec; 0x9e; 0x52; 0xb5; 0xf5; 0x1c; 0x72;
                           (* MOV (% rbx) (Imm64 (word 8222717178795715636)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xbd; 0xab; 0xc2; 0xe9; 0xc8; 0x35; 0xf6; 0x4c; 0x7a;
                           (* MOV (% rbp) (Imm64 (word 8812689281721680555)) *)
  0x48; 0x21; 0xc5;        (* AND (% rbp) (% rax) *)
  0x48; 0xbf; 0xbf; 0x25; 0xa7; 0x44; 0xd9; 0x92; 0xc4; 0xee;
                           (* MOV (% rdi) (Imm64 (word 17205037938319500735)) *)
  0x48; 0x21; 0xc7;        (* AND (% rdi) (% rax) *)
  0x48; 0xba; 0x58; 0x70; 0xd7; 0x0c; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm64 (word 8805380184)) *)
  0x48; 0x21; 0xd0;        (* AND (% rax) (% rdx) *)
  0x49; 0x01; 0xdf;        (* ADD (% r15) (% rbx) *)
  0x49; 0x11; 0xe8;        (* ADC (% r8) (% rbp) *)
  0x49; 0x11; 0xf9;        (* ADC (% r9) (% rdi) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x4d; 0x89; 0xee;        (* MOV (% r14) (% r13) *)
  0x4d; 0x89; 0xe5;        (* MOV (% r13) (% r12) *)
  0x4d; 0x89; 0xdc;        (* MOV (% r12) (% r11) *)
  0x4d; 0x89; 0xd3;        (* MOV (% r11) (% r10) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x4d; 0x89; 0xf8;        (* MOV (% r8) (% r15) *)
  0x48; 0xff; 0xce;        (* DEC (% rsi) *)
  0x0f; 0x85; 0x2d; 0xff; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294967085)) *)
  0x48; 0x8b; 0x3c; 0x24;  (* MOV (% rdi) (Memop Quadword (%% (rsp,0))) *)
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
  0xeb; 0x65;              (* JMP (Imm8 (word 101)) *)
  0x4d; 0x31; 0xc0;        (* XOR (% r8) (% r8) *)
  0x4d; 0x31; 0xc9;        (* XOR (% r9) (% r9) *)
  0x4d; 0x31; 0xd2;        (* XOR (% r10) (% r10) *)
  0x4d; 0x31; 0xdb;        (* XOR (% r11) (% r11) *)
  0x4d; 0x31; 0xe4;        (* XOR (% r12) (% r12) *)
  0x4d; 0x31; 0xed;        (* XOR (% r13) (% r13) *)
  0x4d; 0x31; 0xf6;        (* XOR (% r14) (% r14) *)
  0x48; 0x85; 0xf6;        (* TEST (% rsi) (% rsi) *)
  0x74; 0x30;              (* JE (Imm8 (word 48)) *)
  0x4c; 0x8b; 0x02;        (* MOV (% r8) (Memop Quadword (%% (rdx,0))) *)
  0x48; 0xff; 0xce;        (* DEC (% rsi) *)
  0x74; 0x28;              (* JE (Imm8 (word 40)) *)
  0x4c; 0x8b; 0x4a; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rdx,8))) *)
  0x48; 0xff; 0xce;        (* DEC (% rsi) *)
  0x74; 0x1f;              (* JE (Imm8 (word 31)) *)
  0x4c; 0x8b; 0x52; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rdx,16))) *)
  0x48; 0xff; 0xce;        (* DEC (% rsi) *)
  0x74; 0x16;              (* JE (Imm8 (word 22)) *)
  0x4c; 0x8b; 0x5a; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rdx,24))) *)
  0x48; 0xff; 0xce;        (* DEC (% rsi) *)
  0x74; 0x0d;              (* JE (Imm8 (word 13)) *)
  0x4c; 0x8b; 0x62; 0x20;  (* MOV (% r12) (Memop Quadword (%% (rdx,32))) *)
  0x48; 0xff; 0xce;        (* DEC (% rsi) *)
  0x74; 0x04;              (* JE (Imm8 (word 4)) *)
  0x4c; 0x8b; 0x6a; 0x28;  (* MOV (% r13) (Memop Quadword (%% (rdx,40))) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x4c; 0x89; 0x77; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r14) *)
  0x48; 0x83; 0xc4; 0x08;  (* ADD (% rsp) (Imm8 (word 8)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let bignum_mod_n448_tmc = define_trimmed "bignum_mod_n448_tmc" bignum_mod_n448_mc;;

let BIGNUM_MOD_N448_EXEC = X86_MK_CORE_EXEC_RULE bignum_mod_n448_tmc;;


(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let n_448 = new_definition `n_448 = 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779`;;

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

let CONG_STEP_LEMMA = prove
 (`!a q p m h w e. (m == h) (mod p) /\ a + q * p = w + e * m
                   ==> (a == e * h + w) (mod p)`,
  NUMBER_TAC);;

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

let BIGNUM_MOD_N448_CORRECT = time prove
 (`!z k x n pc stackpointer.
      nonoverlapping (word pc,0x299) (z,8 * 7) /\
      ALL (nonoverlapping (stackpointer,8))
          [(word pc,0x299); (x,8 * val k); (z,8 * 7)]
      ==> ensures x86
           (\s. bytes_loaded s (word pc) (BUTLAST bignum_mod_n448_tmc) /\
                read RIP s = word(pc + 0xe) /\
                read RSP s = stackpointer /\
                C_ARGUMENTS [z; k; x] s /\
                bignum_from_memory (x,val k) s = n)
           (\s. read RIP s = word (pc + 0x28a) /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RIP; RSI; RAX; RBX; RCX; RDX; RBP; RDI;
                      R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(stackpointer,8)])`,
  X_GEN_TAC `z:int64` THEN W64_GEN_TAC `k:num` THEN
  MAP_EVERY X_GEN_TAC [`x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_TERMRANGE_TAC `k:num` `n:num` THEN

  ASM_CASES_TAC `k < 7` THENL
   [SUBGOAL_THEN `n MOD n_448 = n` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      TRANS_TAC LTE_TRANS `2 EXP (64 * k)` THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC LE_TRANS `2 EXP (64 * 6)` THEN
      ASM_REWRITE_TAC[LE_EXP; n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_DIGITIZE_TAC "n_" `read(memory :> bytes(x,8 * 7)) s0` THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `k < 7 ==> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6`)) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    EXPAND_TAC "n" THEN CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
    ASM_REWRITE_TAC[] THENL
     [X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--18);
      X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--21);
      X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--24);
      X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--27);
      X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--30);
      X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--33);
      X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--34)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_LT])] THEN

  ENSURES_SEQUENCE_TAC `pc + 289`
   `\s. read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = z /\
        (bignum_of_wordlist
          [read R8 s; read R9 s; read R10 s; read R11 s;
           read R12 s; read R13 s; read R14 s] == n) (mod n_448)` THEN
  CONJ_TAC THENL
   [ENSURES_SEQUENCE_TAC `pc + 69`
       `\s. bignum_from_memory(x,k) s = n /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = z /\
            read RCX s = x /\
            read RSI s = word(k - 7) /\
            bignum_of_wordlist
             [read R8 s; read R9 s; read R10 s; read R11 s;
              read R12 s; read R13 s; read R14 s] = highdigits n (k - 7)` THEN
      CONJ_TAC THENL
       [ABBREV_TAC `j = k - 7` THEN VAL_INT64_TAC `j:num` THEN
        SUBGOAL_THEN `word_sub (word k) (word 7):int64 = word j` ASSUME_TAC THENL
         [SUBST1_TAC(SYM(ASSUME `k - 7 = j`)) THEN
          REWRITE_TAC[WORD_SUB] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
        EXPAND_TAC "n" THEN REWRITE_TAC[highdigits] THEN
        REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES; BIGNUM_FROM_MEMORY_DIV] THEN
        ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
        SUBST1_TAC(SYM(ASSUME `k - 7 = j`)) THEN
        ASM_SIMP_TAC[ARITH_RULE `7 <= k ==> k - (k - 7) = 7`] THEN
        ABBREV_TAC `m = bignum_from_memory(word_add x (word (8 * j)),7) s0` THEN
        SUBGOAL_THEN `m < 2 EXP (64 * 7)` ASSUME_TAC THENL
         [EXPAND_TAC "m" THEN REWRITE_TAC[BIGNUM_FROM_MEMORY_BOUND]; ALL_TAC] THEN
        RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
        BIGNUM_LDIGITIZE_TAC "m_"
         `read (memory :> bytes (word_add x (word(8 * j)),8 * 7)) s0` THEN
        X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--12) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o MATCH_MP (ARITH_RULE
         `7 <= k ==> k = 7 \/ 7 < k`)) THENL
         [GHOST_INTRO_TAC `d0:int64` `read R8` THEN
          GHOST_INTRO_TAC `d1:int64` `read R9` THEN
          GHOST_INTRO_TAC `d2:int64` `read R10` THEN
          GHOST_INTRO_TAC `d3:int64` `read R11` THEN
          GHOST_INTRO_TAC `d4:int64` `read R12` THEN
          GHOST_INTRO_TAC `d5:int64` `read R13` THEN
          GHOST_INTRO_TAC `d6:int64` `read R14` THEN
          REWRITE_TAC[SUB_REFL; HIGHDIGITS_0] THEN
          ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--2) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONG_REFL];
          ALL_TAC] THEN
        SUBGOAL_THEN `0 < k - 7 /\ ~(k - 7 = 0)` STRIP_ASSUME_TAC THENL
         [SIMPLE_ARITH_TAC; ALL_TAC] THEN
        ENSURES_WHILE_PDOWN_TAC `k - 7` `pc + 78` `pc + 283`
         `\i s. (bignum_from_memory(x,k) s = n /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = z /\
                 read RCX s = x /\
                 read RSI s = word i /\
                 (bignum_of_wordlist
                   [read R8 s; read R9 s; read R10 s; read R11 s;
                    read R12 s; read R13 s; read R14 s] == highdigits n i)
                 (mod n_448)) /\
                (read ZF s <=> i = 0)` THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [VAL_INT64_TAC `k - 7` THEN REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
          ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--2) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONG_REFL];
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `i:num` THEN
          GHOST_INTRO_TAC `m0:int64` `read R8` THEN
          GHOST_INTRO_TAC `m1:int64` `read R9` THEN
          GHOST_INTRO_TAC `m2:int64` `read R10` THEN
          GHOST_INTRO_TAC `m3:int64` `read R11` THEN
          GHOST_INTRO_TAC `m4:int64` `read R12` THEN
          GHOST_INTRO_TAC `m5:int64` `read R13` THEN
          GHOST_INTRO_TAC `m6:int64` `read R14` THEN
          GLOBALIZE_PRECONDITION_TAC THEN ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `w:int64 = word(bigdigit n i)` THEN
          SUBGOAL_THEN `bigdigit n i = val(w:int64)` ASSUME_TAC THENL
           [EXPAND_TAC "w" THEN SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; BIGDIGIT_BOUND];
            ALL_TAC] THEN
          ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
          X86_ACCSTEPS_TAC BIGNUM_MOD_N448_EXEC [2;6;7;8;11;12;13;16;17;18] (1--18) THEN
          SUBGOAL_THEN
           `bignum_of_wordlist[mullo_s2;sum_s7;sum_s12;sum_s17;sum_s18] =
            val(m6:int64) *
    0x20cd77058eec492d944a725bf7a4cf635c8e9c2ab721cf5b5529eec34`
          ASSUME_TAC THENL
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
          VAL_INT64_TAC `i + 1` THEN
          ASSUME_TAC(SPEC `i:num` WORD_INDEX_WRAP) THEN
          SUBGOAL_THEN `i:num < k` ASSUME_TAC THENL [SIMPLE_ARITH_TAC; ALL_TAC] THEN
          MP_TAC(SPECL [`k:num`; `x:int64`; `s18:x86state`; `i:num`]
                BIGDIGIT_BIGNUM_FROM_MEMORY) THEN
          ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
          DISCH_THEN(MP_TAC o AP_TERM `word:num->int64` o SYM) THEN
          ASM_REWRITE_TAC[WORD_VAL] THEN DISCH_TAC THEN
          X86_ACCSTEPS_TAC BIGNUM_MOD_N448_EXEC
           [19;20;21;22;23;24;25;35;36;37;38;39] (19--47) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
          CONJ_TAC THENL [CONV_TAC WORD_RULE; DISCH_THEN SUBST1_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_AND_MASK]) THEN
          RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_RED_CONV ORELSEC NUM_EXP_CONV))) THEN
          SUBGOAL_THEN
           `bignum_of_wordlist
             [sum_s19;sum_s20;sum_s21;sum_s22;sum_s23;sum_s24;sum_s25] +
            2 EXP 448 * bitval carry_s25 =
            (val(w:int64) + 2 EXP 64 * bignum_of_wordlist[m0;m1;m2;m3;m4;m5]) +
            bignum_of_wordlist[mullo_s2;sum_s7;sum_s12;sum_s17;sum_s18]`
          ASSUME_TAC THENL
           [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES;
                        bignum_of_wordlist] THEN
            ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
            DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN
           `bignum_of_wordlist [sum_s35;sum_s36;sum_s37;sum_s38;sum_s39] +
            2 EXP 320 * bitval carry_s39 =
            bignum_of_wordlist[sum_s19;sum_s20;sum_s21;sum_s22;sum_s23] +
            bitval carry_s25 *
            0x20cd77058eec492d944a725bf7a4cf635c8e9c2ab721cf5b5529eec34`
          ASSUME_TAC THENL
           [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES;
                        bignum_of_wordlist] THEN
            ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE o
              map (CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM REAL_OF_NUM_MUL])))) THEN
            DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
            ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
          MP_TAC(SPECL
           [`val(w:int64) + 2 EXP 64 * bignum_of_wordlist[m0;m1;m2;m3;m4;m5]`;
            `bignum_of_wordlist[mullo_s2;sum_s7;sum_s12;sum_s17;sum_s18]`;
            `bignum_of_wordlist
              [sum_s19;sum_s20;sum_s21;sum_s22;sum_s23;sum_s24;sum_s25]`;
            `bignum_of_wordlist[sum_s19;sum_s20;sum_s21;sum_s22;sum_s23]`;
            `bignum_of_wordlist[sum_s24;sum_s25]`;
            `bignum_of_wordlist[sum_s35;sum_s36;sum_s37;sum_s38;sum_s39]`;
            `carry_s25:bool`; `carry_s39:bool`;
            `0x20cd77058eec492d944a725bf7a4cf635c8e9c2ab721cf5b5529eec34`]
           N448_FOLD_LEMMA) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THENL
             [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_CLAUSES;
                          bignum_of_wordlist] THEN BOUNDER_TAC[];
              FIRST_ASSUM(fun th ->
                if is_eq(concl th) &&
                   lhand(concl th) =
                   `bignum_of_wordlist[mullo_s2;sum_s7;sum_s12;sum_s17;sum_s18]`
                then SUBST1_TAC th else NO_TAC) THEN
              MP_TAC(SPEC `m6:int64` VAL_BOUND_64) THEN ARITH_TAC;
              CONV_TAC NUM_REDUCE_CONV;
              REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
              REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_CLAUSES;
                          bignum_of_wordlist] THEN BOUNDER_TAC[];
              FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC];
            DISCH_TAC] THEN
          ONCE_REWRITE_TAC[HIGHDIGITS_STEP] THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC CONG_STEP_LEMMA THEN
          EXISTS_TAC `4 * (val(m6:int64) + bitval carry_s25)` THEN
          EXISTS_TAC `bignum_of_wordlist[m0;m1;m2;m3;m4;m5;m6]` THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            is_eq c &&
            (can (find_term ((=) `carry_s25:bool`)) c ||
             lhand c =
             `bignum_of_wordlist[mullo_s2;sum_s7;sum_s12;sum_s17;sum_s18]`)))) THEN
          REWRITE_TAC[bignum_of_wordlist; n_448] THEN ARITH_TAC;
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `i:num` THEN
          ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
          ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC BIGNUM_MOD_N448_EXEC [1] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
          GHOST_INTRO_TAC `d0:int64` `read R8` THEN
          GHOST_INTRO_TAC `d1:int64` `read R9` THEN
          GHOST_INTRO_TAC `d2:int64` `read R10` THEN
          GHOST_INTRO_TAC `d3:int64` `read R11` THEN
          GHOST_INTRO_TAC `d4:int64` `read R12` THEN
          GHOST_INTRO_TAC `d5:int64` `read R13` THEN
          GHOST_INTRO_TAC `d6:int64` `read R14` THEN
          REWRITE_TAC[HIGHDIGITS_0] THEN
          ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC BIGNUM_MOD_N448_EXEC [1] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]];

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
    N448_FINAL_TAC BIGNUM_MOD_N448_EXEC 1 1]);;

let BIGNUM_MOD_N448_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z k x n pc stackpointer returnaddress.
      nonoverlapping (word_sub stackpointer (word 56),64) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 56),56))
          [(word pc,LENGTH bignum_mod_n448_tmc); (x,8 * val k)] /\
      nonoverlapping (word pc,LENGTH bignum_mod_n448_tmc) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) bignum_mod_n448_tmc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                C_ARGUMENTS [z; k; x] s /\
                bignum_from_memory (x,val k) s = n)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 56),56)])`,
  X86_PROMOTE_RETURN_STACK_TAC bignum_mod_n448_tmc BIGNUM_MOD_N448_CORRECT
    `[RBX; RBP; R12; R13; R14; R15]` 56);;

let BIGNUM_MOD_N448_SUBROUTINE_CORRECT = time prove
 (`!z k x n pc stackpointer returnaddress.
      nonoverlapping (word_sub stackpointer (word 56),64) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 56),56))
          [(word pc,LENGTH bignum_mod_n448_mc); (x,8 * val k)] /\
      nonoverlapping (word pc,LENGTH bignum_mod_n448_mc) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) bignum_mod_n448_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                C_ARGUMENTS [z; k; x] s /\
                bignum_from_memory (x,val k) s = n)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 56),56)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MOD_N448_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_mod_n448_windows_mc = define_from_elf
   "bignum_mod_n448_windows_mc" "x86/curve448/bignum_mod_n448.obj";;

let bignum_mod_n448_windows_tmc = define_trimmed "bignum_mod_n448_windows_tmc" bignum_mod_n448_windows_mc;;

let BIGNUM_MOD_N448_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z k x n pc stackpointer returnaddress.
      nonoverlapping (word_sub stackpointer (word 72),80) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 72),72))
          [(word pc,LENGTH bignum_mod_n448_windows_tmc); (x,8 * val k)] /\
      nonoverlapping (word pc,LENGTH bignum_mod_n448_windows_tmc) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) bignum_mod_n448_windows_tmc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                WINDOWS_C_ARGUMENTS [z; k; x] s /\
                bignum_from_memory (x,val k) s = n)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 72),72)])`,
  WINDOWS_X86_WRAP_STACK_TAC
    bignum_mod_n448_windows_tmc bignum_mod_n448_tmc
    BIGNUM_MOD_N448_CORRECT
    `[RBX; RBP; R12; R13; R14; R15]` 56);;

let BIGNUM_MOD_N448_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z k x n pc stackpointer returnaddress.
      nonoverlapping (word_sub stackpointer (word 72),80) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 72),72))
          [(word pc,LENGTH bignum_mod_n448_windows_mc); (x,8 * val k)] /\
      nonoverlapping (word pc,LENGTH bignum_mod_n448_windows_mc) (z,8 * 7)
      ==> ensures x86
           (\s. bytes_loaded s (word pc) bignum_mod_n448_windows_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                WINDOWS_C_ARGUMENTS [z; k; x] s /\
                bignum_from_memory (x,val k) s = n)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 72),72)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MOD_N448_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mod_n448" subroutine_signatures)
    BIGNUM_MOD_N448_CORRECT
    BIGNUM_MOD_N448_EXEC;;

let BIGNUM_MOD_N448_SAFE = time prove
 (`exists f_events.
     forall e z k x pc stackpointer.
        nonoverlapping (word pc,665) (z,8 * 7) /\
        ALL (nonoverlapping (stackpointer,8))
        [word pc,665; x,8 * val k; z,8 * 7]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) (BUTLAST bignum_mod_n448_tmc) /\
                 read RIP s = word (pc + 14) /\
                 read RSP s = stackpointer /\
                 C_ARGUMENTS [z; k; x] s /\
                 read events s = e)
            (\s.
                 read RIP s = word (pc + 650) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x z k pc stackpointer /\
                      memaccess_inbounds e2
                      [x,val k * 8; z,56; stackpointer,8]
                      [z,56; stackpointer,8]))
            (MAYCHANGE
             [RIP; RSI; RAX; RBX; RCX; RDX; RBP; RDI; R8; R9; R10; R11; R12;
              R13; R14; R15] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [events] ,,
             MAYCHANGE
             [memory :> bignum (z,7); memory :> bytes (stackpointer,8)])`,
  ASSERT_CONCL_TAC full_spec THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (k:int64) (pc:num) (stackpointer:int64).
      if val k = 0 then f_ev_k0 x z k pc stackpointer
      else if val k = 1 then f_ev_k1 x z k pc stackpointer
      else if val k = 2 then f_ev_k2 x z k pc stackpointer
      else if val k = 3 then f_ev_k3 x z k pc stackpointer
      else if val k = 4 then f_ev_k4 x z k pc stackpointer
      else if val k = 5 then f_ev_k5 x z k pc stackpointer
      else if val k = 6 then f_ev_k6 x z k pc stackpointer
      else
        APPEND
          (if val k = 7 then
            f_ev_7 x z k pc stackpointer
           else APPEND
            (f_ev_loop_post x z k pc stackpointer)
            (APPEND
              (ENUMERATEL (val k - 7) (f_ev_loop x z k pc stackpointer))
              (f_ev_loop_pre x z k pc stackpointer)))
          (f_ev_1 x z k pc stackpointer)
      :(uarch_event) list` THEN

  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN

  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALL] THEN
  REPEAT STRIP_TAC THEN

  ABBREV_TAC `k' = val (k:int64)` THEN
  SUBGOAL_THEN `k' < 2 EXP 64` ASSUME_TAC THENL [
    EXPAND_TAC "k'" THEN MATCH_ACCEPT_TAC VAL_BOUND_64; ALL_TAC
  ] THEN
  ASM_CASES_TAC `k' < 7` THENL [
    FIRST_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
      `k < 7 ==> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6`)) THEN
    STRIP_TAC THENL [
      ASM_REWRITE_TAC[ARITH] THEN
      X86_SIM_TAC BIGNUM_MOD_N448_EXEC (1--18) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      X86_SIM_TAC BIGNUM_MOD_N448_EXEC (1--21) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      X86_SIM_TAC BIGNUM_MOD_N448_EXEC (1--24) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      X86_SIM_TAC BIGNUM_MOD_N448_EXEC (1--27) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      X86_SIM_TAC BIGNUM_MOD_N448_EXEC (1--30) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      X86_SIM_TAC BIGNUM_MOD_N448_EXEC (1--33) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      X86_SIM_TAC BIGNUM_MOD_N448_EXEC (1--34) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;
    ];

    ALL_TAC
  ] THEN

  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
    `~(k < 7) ==> ~(k = 0) /\ ~(k = 1) /\ ~(k = 2) /\ ~(k = 3) /\
                  ~(k = 4) /\ ~(k = 5) /\ ~(k = 6)`)) THEN
  ASM_REWRITE_TAC[] THEN

  ENSURES_EVENTS_SEQUENCE_TAC `pc + 69`
   `\s. read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = z /\
        read RCX s = x /\
        read RSI s = word(k' - 7)` THEN CONJ_TAC THENL [
    X86_SIM_TAC ~canonicalize_pc_diff:false
      BIGNUM_MOD_N448_EXEC (1--12) THEN
    CONJ_TAC THENL [
      IMP_REWRITE_TAC[GSYM WORD_SUB2] THEN
      EXPAND_TAC "k'" THEN ASM_REWRITE_TAC[WORD_VAL] THEN ASM_ARITH_TAC;
      ALL_TAC
    ] THEN
    SUBGOAL_THEN
      `8 * val (word_sub k (word 7):int64) = (8 * (k' - 7))` MP_TAC THENL [
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL [
        IMP_REWRITE_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN SIMPLE_ARITH_TAC;
        SIMPLE_ARITH_TAC];
      ALL_TAC
    ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
    REWRITE_TAC[ASSUME `val (k:int64) = k'`] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    ALL_TAC
  ] THEN

  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
   `~(k' < 7) ==> k' = 7 \/ (~(k' = 7) /\ 7 < k')`))
  THENL
   [ASM_REWRITE_TAC[SUB_REFL;MULT_0] THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--60) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN
    CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
    CONJ_TAC THENL [ CONV_TAC (ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
      FULL_UNIFY_F_EVENTS_TAC; ALL_TAC ] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    ALL_TAC] THEN

  ASM_REWRITE_TAC[] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `k' - 7` `pc + 78` `pc + 289`
   `\i s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = z /\
          read RCX s = x /\
          read RSI s = word ((k' - 7) - i)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [
    SIMPLE_ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [
      IMP_REWRITE_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN
      SIMPLE_ARITH_TAC;

      ALL_TAC
    ] THEN
    CONJ_TAC THENL [REWRITE_TAC[SUB_0]; ALL_TAC] THEN
    SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
    REWRITE_TAC[ASSUME `val (k:int64) = k'`] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    ALL_TAC;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--58) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC
  ] THEN

  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  MAP_EVERY VAL_INT64_TAC [`k':num`; `k'-7`; `k' - 7 - i`] THEN
  X86_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--48) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [
    REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN
    IMP_REWRITE_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    REPEAT CONJ_TAC THENL [
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN SIMPLE_ARITH_TAC;
      SIMPLE_ARITH_TAC;
    ];
    ALL_TAC
  ] THEN
  CONJ_TAC THENL [
    IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
    [ AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC ];
    ALL_TAC
  ] THEN
  SUBGOAL_THEN `word_sub (word (k' - 7 - i)) (word 1) =
                word (k' - 7 - (i + 1)):int64` SUBST_ALL_TAC THENL [
    IMP_REWRITE_TAC[WORD_SUB2] THEN
    CONJ_TAC THENL [ AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];
    ALL_TAC
  ] THEN
  SUBGOAL_THEN `word (8 * (k' - 7 - i) + 18446744073709551608):int64 =
                word (8 * (k' - 7 - (i + 1)))` SUBST_ALL_TAC THENL [
    REWRITE_TAC[WORD_BLAST
      `word (x + 18446744073709551608) = word_sub (word x) (word 8):int64`] THEN
    IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL [
      AP_TERM_TAC THEN SIMPLE_ARITH_TAC;
      SIMPLE_ARITH_TAC
    ];
    ALL_TAC
  ] THEN
  SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
  REWRITE_TAC[ASSUME `val (k:int64) = k'`] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MOD_N448_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z k x pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 56),64) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 56),56))
        [word pc,LENGTH bignum_mod_n448_tmc; x,8 * val k] /\
        nonoverlapping (word pc,LENGTH bignum_mod_n448_tmc) (z,8 * 7)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_mod_n448_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; k; x] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events x z k pc (word_sub stackpointer (word 56))
                        returnaddress /\
                      memaccess_inbounds e2
                        [x,val k * 8; z,56; word_sub stackpointer (word 56),8;
                         word_sub stackpointer (word 48),56]
                        [z,56; word_sub stackpointer (word 56),8;
                         word_sub stackpointer (word 48),48]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bignum (z,7);
              memory :> bytes (word_sub stackpointer (word 56),56)])`,
  X86_PROMOTE_RETURN_STACK_TAC bignum_mod_n448_tmc BIGNUM_MOD_N448_SAFE
    `[RBX; RBP; R12; R13; R14; R15]` 56
  THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MOD_N448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z k x pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 56),64) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 56),56))
        [word pc,LENGTH bignum_mod_n448_mc; x,8 * val k] /\
        nonoverlapping (word pc,LENGTH bignum_mod_n448_mc) (z,8 * 7)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_mod_n448_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [z; k; x] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events x z k pc (word_sub stackpointer (word 56))
                        returnaddress /\
                      memaccess_inbounds e2
                        [x,val k * 8; z,56; word_sub stackpointer (word 56),8;
                         word_sub stackpointer (word 48),56]
                        [z,56; word_sub stackpointer (word 56),8;
                         word_sub stackpointer (word 48),48]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bignum (z,7);
              memory :> bytes (word_sub stackpointer (word 56),56)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MOD_N448_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MOD_N448_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z k x pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 72),80) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 72),72))
        [word pc,LENGTH bignum_mod_n448_windows_tmc; x,8 * val k] /\
        nonoverlapping (word pc,LENGTH bignum_mod_n448_windows_tmc) (z,8 * 7)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_mod_n448_windows_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [z; k; x] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events x z k pc (word_sub stackpointer (word 72))
                        returnaddress /\
                      memaccess_inbounds e2
                        [x,val k * 8; z,56; word_sub stackpointer (word 72),8;
                         word_sub stackpointer (word 64),72]
                        [z,56; word_sub stackpointer (word 72),8;
                         word_sub stackpointer (word 64),64]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bignum (z,7);
              memory :> bytes (word_sub stackpointer (word 72),72)])`,
  WINDOWS_X86_WRAP_STACK_TAC
    bignum_mod_n448_windows_tmc bignum_mod_n448_tmc
    BIGNUM_MOD_N448_SAFE
    `[RBX; RBP; R12; R13; R14; R15]` 56
  THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MOD_N448_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e z k x pc stackpointer returnaddress.
        nonoverlapping (word_sub stackpointer (word 72),80) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 72),72))
        [word pc,LENGTH bignum_mod_n448_windows_mc; x,8 * val k] /\
        nonoverlapping (word pc,LENGTH bignum_mod_n448_windows_mc) (z,8 * 7)
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) bignum_mod_n448_windows_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [z; k; x] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events x z k pc (word_sub stackpointer (word 72))
                        returnaddress /\
                      memaccess_inbounds e2
                        [x,val k * 8; z,56; word_sub stackpointer (word 72),8;
                         word_sub stackpointer (word 64),72]
                        [z,56; word_sub stackpointer (word 72),8;
                         word_sub stackpointer (word 64),64]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bignum (z,7);
              memory :> bytes (word_sub stackpointer (word 72),72)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MOD_N448_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
